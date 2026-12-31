/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

/-!
# Marked columns in an incidence relation

For each nonempty subfamily of columns, a row isolates one column.
Choosing this column first, then repeating on those left, is exactly a
triangular incidence certificate. Deletions use old columns and links add
columns which none of the old rows contains.
-/

@[expose] public section

namespace Cerny204.Wide

open Finset
open scoped Classical

variable {α β γ δ : Type*} {D C : Finset α} {X Y : Finset β} {R : β → α → Prop}

/-- A set of columns admitting an order with a new mark at every step. -/
def Visible (R : β → α → Prop) (C : Finset α) (X : Finset β) : Prop :=
  ∀ Z ⊆ X, Z.Nonempty → ∃ x ∈ Z, ∃ T ∈ C, R x T ∧ ∀ y ∈ Z, R y T → y = x

theorem visible_empty (R : β → α → Prop) (C : Finset α) : Visible R C ∅ := by
  intro Z sub nz
  obtain ⟨x, hx⟩ := nz
  exact (notMem_empty x (sub hx)).elim

theorem visible_one {x : β} {T : α} (ht : T ∈ C) (hx : R x T) :
    Visible R C {x} := by
  intro Z sub nz
  obtain ⟨y, hy⟩ := nz
  have eq := mem_singleton.mp (sub hy)
  subst y
  exact ⟨x, hy, T, ht, hx, fun _ hz _ ↦ mem_singleton.mp (sub hz)⟩

theorem Visible.covers (ok : Visible R C X) {x : β} (hx : x ∈ X) :
    ∃ T ∈ C, R x T := by
  obtain ⟨y, hy, T, ht, rel, _⟩ := ok {x} (singleton_subset_iff.mpr hx) (singleton_nonempty x)
  rw [mem_singleton.mp hy] at rel
  exact ⟨T, ht, rel⟩

theorem Visible.extend (ok : Visible R D X) (sub : D ⊆ C) : Visible R C X := by
  intro Z incl nz
  obtain ⟨x, hx, T, ht, rel, only⟩ := ok Z incl nz
  exact ⟨x, hx, T, sub ht, rel, only⟩

theorem Visible.lift [DecidableEq δ] {C' : Finset γ} {R' : δ → γ → Prop}
    (ok : Visible R C X) (f : α → γ) (g : β → δ) (rows : ∀ T ∈ C, f T ∈ C')
    (iff : ∀ x ∈ X, ∀ T ∈ C, R' (g x) (f T) ↔ R x T) :
    Visible R' C' (X.image g) := by
  intro Z incl nz
  let W := X.filter fun x ↦ g x ∈ Z
  have ne : W.Nonempty := by
    obtain ⟨y, hy⟩ := nz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (incl hy)
    exact ⟨x, mem_filter.mpr ⟨hx, hy⟩⟩
  obtain ⟨x, hx, T, ht, rel, only⟩ := ok W (filter_subset ..) ne
  obtain ⟨xx, xz⟩ := mem_filter.mp hx
  refine ⟨g x, xz, f T, rows _ ht, (iff x xx T ht).mpr rel, ?_⟩
  intro y hy related
  obtain ⟨z, hz, rfl⟩ := mem_image.mp (incl hy)
  exact congrArg g (only _ (mem_filter.mpr ⟨hz, hy⟩) ((iff z hz T ht).mp related))

theorem Visible.join [DecidableEq β] (old : Visible R D X) (more : Visible R C Y)
    (sub : D ⊆ C) (fresh : ∀ y ∈ Y, ∀ T ∈ D, ¬R y T) :
    Visible R C (X ∪ Y) ∧ (X ∪ Y).card = X.card + Y.card := by
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨T, ht, rel⟩ := old.covers hx
    exact fresh _ hy _ ht rel
  refine ⟨?_, card_union_of_disjoint dis⟩
  intro Z incl nz
  by_cases ne : (Z ∩ X).Nonempty
  · obtain ⟨x, hx, T, ht, rel, unique⟩ := old _ inter_subset_right ne
    refine ⟨x, (mem_inter.mp hx).1, T, sub ht, rel, ?_⟩
    intro y hy h
    have yy := (mem_union.mp (incl hy)).resolve_right fun h' ↦ fresh _ h' _ ht h
    exact unique _ (mem_inter.mpr ⟨hy, yy⟩) h
  · apply more Z _ nz
    intro y hy
    exact (mem_union.mp (incl hy)).resolve_left fun hx ↦ ne ⟨y, mem_inter.mpr ⟨hy, hx⟩⟩

section Families

variable {Q : Type*} [DecidableEq Q] {A : Finset (Finset Q)} {v : Q} {m : ℕ}

/-- Rows containing exactly m states. -/
def Uniform (A : Finset (Finset Q)) (m : ℕ) : Prop := ∀ T ∈ A, T.card = m

/-- Points actually used by A. -/
def ground (A : Finset (Finset Q)) := A.biUnion id

/-- The rows avoiding v. -/
def deletion (A : Finset (Finset Q)) (v : Q) := A.filter fun T ↦ v ∉ T

/-- The rows through v with v itself removed. -/
def link (A : Finset (Finset Q)) (v : Q) :=
  (A.filter fun T ↦ v ∈ T).image fun T ↦ T.erase v

theorem mem_ground : v ∈ ground A ↔ ∃ T ∈ A, v ∈ T := by
  simp only [ground, mem_biUnion, id_eq]

theorem in_ground {T : Finset Q} (ht : T ∈ A) : T ⊆ ground A :=
  fun _ hx ↦ mem_ground.mpr ⟨T, ht, hx⟩

theorem mem_deletion {T : Finset Q} :
    T ∈ deletion A v ↔ T ∈ A ∧ v ∉ T := mem_filter

theorem mem_link {T : Finset Q} : T ∈ link A v ↔ v ∉ T ∧ insert v T ∈ A := by
  constructor
  · intro h
    obtain ⟨U, hu, rfl⟩ := mem_image.mp h
    obtain ⟨ha, hv⟩ := mem_filter.mp hu
    exact ⟨by simp, by rw [insert_erase hv]; exact ha⟩
  · rintro ⟨hv, ha⟩
    exact mem_image.mpr ⟨insert v T, mem_filter.mpr ⟨ha, mem_insert_self ..⟩, erase_insert hv⟩

theorem deletion_smaller (hv : v ∈ ground A) : deletion A v ⊂ A := by
  obtain ⟨T, ht, inT⟩ := mem_ground.mp hv
  exact filter_ssubset.mpr ⟨T, ht, not_not.mpr inT⟩

theorem Uniform.del (h : Uniform A m) (v : Q) : Uniform (deletion A v) m :=
  fun _ ht ↦ h _ (mem_deletion.mp ht).1

theorem Uniform.through (h : Uniform A (m + 1)) (v : Q) : Uniform (link A v) m := by
  intro T ht
  obtain ⟨hv, mem⟩ := mem_link.mp ht
  have eq := h _ mem
  rw [card_insert_of_notMem hv] at eq
  omega

theorem Uniform.cap (h : Uniform A m) :
    A.card ≤ (ground A).card.choose m := by
  have sub : A ⊆ (ground A).powersetCard m :=
    fun _ ht ↦ mem_powersetCard.mpr ⟨in_ground ht, h _ ht⟩
  exact (card_le_card sub).trans_eq (card_powersetCard ..)

theorem deletion_link (A : Finset (Finset Q)) (v : Q) :
    (deletion A v).card + (link A v).card = A.card := by
  have inj : Set.InjOn (fun T : Finset Q ↦ T.erase v) ↑(A.filter fun T ↦ v ∈ T) := by
    intro T ht U hu eq
    calc
      T = insert v (T.erase v) := (insert_erase (mem_filter.mp ht).2).symm
      _ = insert v (U.erase v) := congrArg (insert v) eq
      _ = U := insert_erase (mem_filter.mp hu).2
  unfold deletion link
  rw [card_image_of_injOn inj, Nat.add_comm, card_filter_add_card_filter_not]

/-- Double count a row together with a used point outside it. -/
theorem Uniform.outside (h : Uniform A m) :
    ∑ v ∈ ground A, (deletion A v).card = A.card * ((ground A).card - m) := by
  unfold deletion
  simp only [card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro T ht
  rw [← card_filter]
  have eq : (ground A).filter (fun v ↦ v ∉ T) = ground A \ T := by
    ext x
    simp only [mem_filter, mem_sdiff]
  rw [eq, card_sdiff_of_subset (in_ground ht), h T ht]

theorem Uniform.by_average (h : Uniform A m) {B D : ℕ} (enough : m < (ground A).card)
    (limit : D * (ground A).card ≤ B * ((ground A).card - m))
    (small : ∀ v ∈ ground A, (deletion A v).card ≤ D) : A.card ≤ B := by
  have sum := sum_le_sum small
  rw [h.outside, sum_const_nat (m := D) (by intros; rfl), Nat.mul_comm _ D] at sum
  exact Nat.le_of_mul_le_mul_right (sum.trans limit) (by omega)

end Families

end Cerny204.Wide
