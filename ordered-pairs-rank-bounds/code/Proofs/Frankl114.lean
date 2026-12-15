/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Columns114
public import Orders114

/-!
# The Frankl–Pin inequality with one reserved set of states
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset

variable {Q : Type*} [DecidableEq Q] {Y : Finset Q} {b : ℕ}

variable {P : Finset (Finset Q)}

/-- Every nonempty selection of the marked pairs admits one support containing
exactly one of its marks. This formulation does not need to sort the marks. -/
def Separated (P : Finset (Finset Q)) (b : ℕ) : Prop :=
  ∀ F ⊆ P, F.Nonempty → ∃ p ∈ F, ∃ T : Finset Q, T.card = b ∧
    p ⊆ T ∧ ∀ q ∈ F, q ⊆ T → q = p

variable [Fintype Q]

theorem frankl (pair : ∀ p ∈ P, p.card = 2) (sep : Separated P b) :
    P.card ≤ (Fintype.card Q-b+2).choose 2 := by
  classical
  obtain ⟨row,read,ok⟩ := detector Q b
  let V := Coord (Fintype.card Q-b) → ℚ
  let free (F : Finset (Finset Q)) : Submodule ℚ V :=
    ⨅ p ∈ F, LinearMap.ker (read p)
  have mem (F : Finset (Finset Q)) (x : V) :
      x ∈ free F ↔ ∀ p ∈ F, read p x = 0 := by
    simp only [free,Submodule.mem_iInf,LinearMap.mem_ker]
  have cost (F : Finset (Finset Q)) (sub : F ⊆ P) :
      F.card+Module.finrank ℚ (free F) ≤ Module.finrank ℚ V := by
    induction F using Finset.strongInductionOn with
    | _ F ih =>
      by_cases z : F = ∅
      · rw [z,card_empty,zero_add]
        exact Submodule.finrank_le _
      obtain ⟨p,mp,T,ct,pt,alone⟩ := sep F sub (nonempty_iff_ne_empty.mpr z)
      have cheaper := ih (F.erase p) (erase_ssubset mp) ((erase_subset ..).trans sub)
      have gain : free F < free (F.erase p) := by
        apply lt_of_le_of_ne
        · intro x h
          exact (mem _ _).mpr fun q mq ↦ (mem _ _).mp h q (mem_erase.mp mq).2
        intro eq
        have prev : row T ∈ free (F.erase p) := by
          apply (mem _ _).mpr
          intro q mq
          obtain ⟨ne,f⟩ := mem_erase.mp mq
          by_contra nz
          exact ne (alone q f ((ok T ct q (pair _ (sub f))).mp nz))
        rw [← eq] at prev
        exact (ok T ct p (pair _ (sub mp))).mpr pt ((mem _ _).mp prev p mp)
      have lt := Submodule.finrank_lt_finrank_of_lt gain
      have card := card_erase_add_one mp
      omega
  have bound : P.card ≤ Module.finrank ℚ V := (Nat.le_add_right _ _).trans (cost P (Subset.refl _))
  simpa only [V,Module.finrank_pi,card_columns] using bound

variable {T E : ℕ → Finset Q} {I : Finset ℕ}

/-- Since none of the selected marks lies wholly in Y we can prepend
all the pairs formed outside a fixed set of b−2 helpers in Y. -/
theorem reserved (large : 2 ≤ b) (yr : b ≤ Y.card)
    (size : ∀ i ∈ I, (T i).card = b)
    (pair : ∀ i ∈ I, (E i).card = 2)
    (hold : ∀ i ∈ I, E i ⊆ T i)
    (outside : ∀ i ∈ I, ¬E i ⊆ Y)
    (fresh : ∀ i ∈ I, ∀ j ∈ I, i < j → ¬ E i ⊆ T j) :
    I.card + (Y.card-b+2).choose 2 ≤ (Fintype.card Q-b+2).choose 2 := by
  classical
  obtain ⟨R,inside,rc⟩ := exists_subset_card_eq (show b-2 ≤ Y.card by omega)
  let W := Y \ R
  let P := W.powersetCard 2
  let F := I.image E
  have pad (p : Finset Q) (m : p ∈ P) : p ⊆ W ∧ p.card = 2 := mem_powersetCard.mp m
  have both (p : Finset Q) (m : p ∈ F ∪ P) : p.card = 2 := by
    rcases mem_union.mp m with h|h
    · obtain ⟨i,mi,rfl⟩ := mem_image.mp h
      exact pair i mi
    exact (pad p h).2
  have prior : Separated (F ∪ P) b := by
    intro D sub ne
    by_cases act : ∃ p ∈ D, p ∈ P
    · obtain ⟨p,mp,hp⟩ := act
      obtain ⟨pw,pc⟩ := pad p hp
      have dis : Disjoint p R := disjoint_left.mpr fun _ m ↦ (mem_sdiff.mp (pw m)).2
      refine ⟨p,mp,p ∪ R,?_,subset_union_left,?_⟩
      · rw [card_union_of_disjoint dis,pc,rc]
        omega
      intro q mq incl
      rcases mem_union.mp (sub mq) with mf|ma
      · obtain ⟨i,mi,rfl⟩ := mem_image.mp mf
        exact (outside i mi (incl.trans (union_subset (pw.trans sdiff_subset) inside))).elim
      apply eq_of_subset_of_card_le _ (by rw [pc,(pad q ma).2])
      intro x mx
      exact (mem_union.mp (incl mx)).resolve_right (mem_sdiff.mp ((pad _ ma).1 mx)).2
    have original (p : Finset Q) (m : p ∈ D) : ∃ i ∈ I, E i = p :=
      mem_image.mp ((mem_union.mp (sub m)).resolve_right fun h ↦ act ⟨p,m,h⟩)
    let J := I.filter fun i ↦ E i ∈ D
    have nz : J.Nonempty := by
      obtain ⟨p,mp⟩ := ne
      obtain ⟨i,mi,rfl⟩ := original p mp
      exact ⟨i,mem_filter.mpr ⟨mi,mp⟩⟩
    let j := J.max' nz
    obtain ⟨mj,w⟩ := mem_filter.mp (J.max'_mem nz)
    refine ⟨E j,w,T j,size _ mj,hold _ mj,?_⟩
    intro q mq incl
    obtain ⟨i,mi,rfl⟩ := original q mq
    have le : i ≤ j := le_max' J i (mem_filter.mpr ⟨mi,mq⟩)
    exact congrArg E (le.eq_or_lt.resolve_right fun l ↦ fresh _ mi _ mj l incl)
  have inj : Set.InjOn E ↑I := by
    intro i mi j mj eq
    rcases lt_trichotomy i j with l|l|l
    · exact (fresh _ mi _ mj l (eq ▸ hold _ mj)).elim
    · exact l
    exact (fresh _ mj _ mi l (eq ▸ hold _ mi)).elim
  have dis : Disjoint F P := by
    apply disjoint_left.mpr
    intro p mp hp
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mp
    exact outside _ mi ((pad _ hp).1.trans sdiff_subset)
  have count := frankl both prior
  have wc : W.card = Y.card-b+2 := by
    have := card_sdiff_add_card_eq_card inside
    unfold W
    omega
  rw [card_union_of_disjoint dis,show F.card=I.card from card_image_iff.mpr inj,
    show P.card=(Y.card-b+2).choose 2 by rw [show P=W.powersetCard 2 from rfl,card_powersetCard,wc]]
    at count
  exact count

end Cerny114
