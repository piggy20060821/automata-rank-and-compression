/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideOff204

/-!
# Sharpness for all pair capacities

Take every (q+2)-set on a fixed set of q+a points, then the sets using
one extra point and q+1 points from a fixed subset of q+b points. A core
of q helpers supplies the exact mark count in both directions. The result
concerns set systems and does not assert realizability as a slow family.
-/

@[expose] public section

namespace Cerny204.Wide

open Finset
open scoped Classical

variable {Q : Type*} [DecidableEq Q] {H D B e S : Finset Q} {x : Q} {k : ℕ}

/-- A complete family followed by a partial block at one extra point. -/
def block (D B : Finset Q) (x : Q) (k : ℕ) : Finset (Finset Q) :=
  D.powersetCard (k + 1) ∪ (B.powersetCard k).image (insert x)

theorem mem_block (sub : B ⊆ D) (fresh : x ∉ B) :
    S ∈ block D B x k ↔ S.card = k + 1 ∧ (S ⊆ D ∨ S ⊆ insert x B) := by
  constructor
  · intro hs
    rcases mem_union.mp hs with old | new
    · obtain ⟨incl, size⟩ := mem_powersetCard.mp old
      exact ⟨size, Or.inl incl⟩
    obtain ⟨T, ht, rfl⟩ := mem_image.mp new
    obtain ⟨incl, size⟩ := mem_powersetCard.mp ht
    have out : x ∉ T := fun hx ↦ fresh (incl hx)
    exact ⟨by rw [card_insert_of_notMem out, size], Or.inr (insert_subset_insert x incl)⟩
  · rintro ⟨size, old | new⟩
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨old, size⟩)
    by_cases hx : x ∈ S
    · refine mem_union_right _ (mem_image.mpr ⟨S.erase x, mem_powersetCard.mpr ⟨?_, ?_⟩,
        insert_erase hx⟩)
      · intro y hy
        obtain ⟨ne, mem⟩ := mem_erase.mp hy
        exact (mem_insert.mp (new mem)).resolve_left ne
      · rw [card_erase_of_mem hx, size, Nat.add_sub_cancel]
    · refine mem_union_left _ (mem_powersetCard.mpr ⟨?_, size⟩)
      intro y hy
      exact sub ((mem_insert.mp (new hy)).resolve_left fun eq ↦ hx (eq ▸ hy))

theorem block_card (fresh : x ∉ B) (distinct : x ∉ D ∨ B.card < k) :
    (block D B x k).card = D.card.choose (k + 1) + B.card.choose k := by
  have outside {U : Finset Q} (hu : U ∈ B.powersetCard k) : x ∉ U :=
    fun h ↦ fresh ((mem_powersetCard.mp hu).1 h)
  have inj : Set.InjOn (fun T : Finset Q ↦ insert x T) ↑(B.powersetCard k) := by
    intro T ht U hu eq
    change insert x T = insert x U at eq
    calc
      T = (insert x T).erase x := (erase_insert (outside ht)).symm
      _ = (insert x U).erase x := by rw [eq]
      _ = U := erase_insert (outside hu)
  have dis : Disjoint (D.powersetCard (k + 1)) ((B.powersetCard k).image (insert x)) := by
    apply disjoint_left.mpr
    intro T ht hm
    obtain ⟨U, hu, rfl⟩ := mem_image.mp hm
    have hx := (mem_powersetCard.mp ht).1 (mem_insert_self ..)
    obtain ⟨incl, size⟩ := mem_powersetCard.mp hu
    exact (distinct.resolve_left (not_not.mpr hx)).not_ge (size.symm.trans_le (card_le_card incl))
  unfold block
  rw [card_union_of_disjoint dis, card_image_of_injOn inj, card_powersetCard, card_powersetCard]

theorem strip_helpers (dis : Disjoint H e) : H ∪ e ⊆ H ∪ D ↔ e ⊆ D := by
  constructor
  · intro sub y hy
    exact (mem_union.mp (sub (mem_union_right _ hy))).resolve_left
      fun h ↦ disjoint_left.mp dis h hy
  · intro sub
    exact union_subset_union (Subset.refl _) sub

theorem block_lift (sub : B ⊆ D) (hx : x ∉ H) (fresh : x ∉ B) (off : Off H e) :
    H ∪ e ∈ block (H ∪ D) (H ∪ B) x (H.card + 1) ↔ e ∈ block D B x 1 := by
  have fresh' : x ∉ H ∪ B := fun h ↦ (mem_union.mp h).elim hx fresh
  have eq : insert x (H ∪ B) = H ∪ insert x B := by
    ext z
    simp only [mem_insert, mem_union]
    tauto
  rw [mem_block (union_subset_union (Subset.refl H) sub) fresh', mem_block sub fresh,
    card_union_of_disjoint off.2, off.1, eq, strip_helpers off.2, strip_helpers off.2]
  simp

theorem block_off (sub : B ⊆ D) (dis : Disjoint H D) (hx : x ∉ H) (fresh : x ∉ B)
    (he : e ∈ block D B x 1) : Off H e := by
  obtain ⟨two, incl⟩ := (mem_block sub fresh).mp he
  refine ⟨two, disjoint_left.mpr ?_⟩
  intro y hy h
  rcases incl with hd | hb
  · exact disjoint_left.mp dis hy (hd h)
  rcases mem_insert.mp (hb h) with rfl | hi
  · exact hx hy
  exact disjoint_left.mp dis hy (sub hi)

variable [Fintype Q]

/-- Sharpness of the upper estimate on families of the given size. -/
theorem block_exact (sub : B ⊆ D) (dis : Disjoint H D) (hx : x ∉ H) (fresh : x ∉ B)
    (distinct : x ∉ D ∨ B.card = 0) :
    let A := block (H ∪ D) (H ∪ B) x (H.card + 1)
    let P := block D B x 1
    Uniform A (H.card + 2) ∧ PairMarks A P ∧ PairBudget A P.card ∧
      P.card = D.card.choose 2 + B.card ∧ A.card = pairCap H.card D.card B.card := by
  intro A P
  have sub' := union_subset_union (Subset.refl H) sub
  have fresh' : x ∉ H ∪ B := fun h ↦ (mem_union.mp h).elim hx fresh
  have split : (H ∪ B).card = H.card + B.card :=
    card_union_of_disjoint (dis.mono_right sub)
  have distinct' : x ∉ H ∪ D ∨ (H ∪ B).card < H.card + 1 := by
    rcases distinct with out | zero
    · exact Or.inl (fun h ↦ (mem_union.mp h).elim hx out)
    · exact Or.inr (by omega)
  have shape : Uniform A (H.card + 2) := fun _ hs ↦ ((mem_block sub' fresh').mp hs).1
  have away (e : Finset Q) (he : e ∈ P) : Off H e := block_off sub dis hx fresh he
  have marks := helper_marks (A := A) away
    (fun _ he ↦ (block_lift sub hx fresh (away _ he)).mpr he)
  have bound : Capacity (fun S ↦ S ∈ A) (H.card + 2) P.card := by
    apply off_capacity (H := H) rfl
    intro S hs _ e off incl
    apply (block_lift sub hx fresh off).mp
    have sz : (H ∪ e).card = H.card + 2 := by rw [card_union_of_disjoint off.2, off.1]
    refine (mem_block sub' fresh').mpr ⟨sz, ?_⟩
    rcases ((mem_block sub' fresh').mp hs).2 with hd | hb
    · exact Or.inl (union_subset subset_union_left (incl.trans hd))
    · exact Or.inr (union_subset
        (subset_union_left.trans (subset_insert _ _)) (incl.trans hb))
  refine ⟨shape, marks, bound A shape (fun _ h ↦ h), ?_, ?_⟩
  · have small : x ∉ D ∨ B.card < 1 := distinct.imp_right (fun h ↦ by omega)
    unfold P
    rw [block_card fresh small, Nat.choose_one_right]
  · unfold A pairCap pointCap
    rw [block_card fresh' distinct', card_union_of_disjoint dis, split]

/-- For every feasible parameter triple, a family on the specified ambient
type actually attains the pair bound, with a certificate of exactly the
prescribed length. -/
theorem pair_sharp (Q : Type*) [DecidableEq Q] [Fintype Q] {q a b : ℕ}
    (residue : b < a) (fit : q + a ≤ Fintype.card Q)
    (extra : b = 0 ∨ q + a < Fintype.card Q) :
    ∃ A P : Finset (Finset Q), Uniform A (q + 2) ∧ PairMarks A P ∧
      PairBudget A (a.choose 2 + b) ∧ P.card = a.choose 2 + b ∧
      A.card = pairCap q a b := by
  obtain ⟨U, _, cu⟩ := exists_subset_card_eq
    (show q + a ≤ (univ : Finset Q).card by simpa using fit)
  obtain ⟨H, hu, ch⟩ := exists_subset_card_eq (show q ≤ U.card by omega)
  let D := U \ H
  have cd : D.card = a := by unfold D; rw [card_sdiff_of_subset hu]; omega
  obtain ⟨B, sub, cb⟩ := exists_subset_card_eq (show b ≤ D.card by omega)
  have dis : Disjoint H D := disjoint_left.mpr fun _ hi hd ↦ (mem_sdiff.mp hd).2 hi
  have choice : ∃ x : Q, x ∉ H ∧ x ∉ B ∧ (x ∉ D ∨ B.card = 0) := by
    rcases extra with zero | large
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < D.card by omega)
      exact ⟨x, fun hh ↦ disjoint_left.mp dis hh hx, by
        intro hh
        have := card_pos.mpr (show B.Nonempty from ⟨x, hh⟩)
        omega, Or.inr (by omega)⟩
    · obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card
        (show U.card < (univ : Finset Q).card by rw [card_univ]; omega)
      have notD : x ∉ D := fun hd ↦ hx (mem_sdiff.mp hd).1
      exact ⟨x, fun hh ↦ hx (hu hh), fun hb ↦ notD (sub hb), Or.inl notD⟩
  obtain ⟨x, hx, fresh, distinct⟩ := choice
  obtain ⟨shape, marks, bound, size, count⟩ := block_exact sub dis hx fresh distinct
  rw [cd, cb] at size
  rw [size] at bound
  rw [cd, cb] at count
  exact ⟨_, _, ch ▸ shape, marks, bound, size, count.trans (by rw [ch])⟩

#print axioms block_exact
#print axioms pair_sharp

end Cerny204.Wide
