/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Records117

/-!
# Pay at a weak endpoint or obtain two large subregions
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}

theorem Run.out_debt (R : Run E N K C I Y z h a) (mi : i ∈ I)
    (m : x ∈ E i) (F U : Finset Q) :
    K i ≤ (spent (N i) F U x).card + (part U F (C i) x).card + a := by
  apply (R.outside i mi x m).trans
  apply Nat.add_le_add_right
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro y hy
  obtain ⟨n,b⟩ := mem_sdiff.mp hy
  by_cases d : y ∉ U ∨ (x ∈ F ↔ y ∈ F)
  · exact mem_union_left _ (mem_filter.mpr ⟨n,d⟩)
  have u : y ∈ U := by tauto
  have r := R.pivot i mi m
  apply mem_union_right
  refine mem_filter.mpr ⟨u,?_⟩
  unfold side
  tauto

theorem Run.in_debt (R : Run E N K C I Y z h a) (mi : i ∈ I) (m : x ∈ E i)
    (sub : J ⊆ I) (le : ∀ j ∈ J, j ≤ i) (localJ : ∀ j ∈ J, E j ⊆ U)
    (cross : Cross E J F) :
    (touches E J x).card ≤ (part U F (C i) x).card + a + 1 := by
  let D := (touches E J x).erase i
  have si : D ⊆ I := (erase_subset ..).trans ((filter_subset ..).trans sub)
  have dec : (touches E J x).card ≤ D.card+1 := by
    by_cases u : i ∈ touches E J x
    · exact (card_erase_add_one u).symm.le
    unfold D
    rw [erase_eq_of_notMem u]
    omega
  have inner : (N i x ∩ C i).card ≤ a := by
    have := R.cap _ mi _ (R.ground _ mi m)
    have := R.outside i mi _ m
    have := card_sdiff_add_card_inter (N i x) (C i)
    omega
  apply dec.trans
  apply Nat.add_le_add_right
  apply le_trans _ (Nat.add_le_add_left inner _)
  apply le_trans _ (card_union_le ..)
  apply R.inject si
  intro j mj
  obtain ⟨ne,f⟩ := mem_erase.mp mj
  obtain ⟨g,hx⟩ := mem_filter.mp f
  obtain ⟨y,hy,eq⟩ := other_end (R.pair j (si mj)) hx
  refine ⟨y,?_,eq⟩
  by_cases e : y ∈ C i
  · exact mem_union_right _ (mem_inter.mpr
      ⟨R.prior _ mi _ (si mj) (lt_of_le_of_ne (le _ g) ne) _ hx hy,e⟩)
  apply mem_union_left
  refine mem_filter.mpr ⟨localJ j g hy,?_⟩
  have p := R.pivot _ mi m
  have u := cross _ g x y eq
  unfold side
  tauto

theorem Run.heavy (R : Run E N K C I Y z h a)
    (sub : J ⊆ I) (mi : i ∈ J) (le : ∀ j ∈ J, j ≤ i)
    (here : ∀ j ∈ J, E j ⊆ U) (cross : Cross E J F)
    (m : x ∈ E i) (large : 3*h ≤ K i) (scale : 2*a+1 ≤ h)
    (no : (spent (N i) F U x).card < (touches E J x).card) :
    h ≤ (part U F (C i) x).card ∧ K i ≤ 3*(part U F (C i) x).card := by
  have := R.out_debt (sub mi) m F U
  have := R.in_debt (sub mi) m sub le here cross
  omega

end Cerny117
