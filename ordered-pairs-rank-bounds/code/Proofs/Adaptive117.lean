/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Regions117

/-!
# A logarithmic dependence on the deficit from a balanced cut
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}

theorem Run.low (R : Run E N K C I Y z h a)
    (scale : 2*a+1 ≤ h) (sub : J ⊆ I) (small : ∀ j ∈ J, K j < 3*h) :
    J.card ≤ 2*h*Y.card := by
  by_cases nil : J = ∅
  · simp [nil]
  let i := J.max' (nonempty_iff_ne_empty.mpr nil)
  have mi : i ∈ J := max'_mem ..
  have old : ∀ j ∈ J.erase i, j < i := by
    intro j mj
    obtain ⟨n,m⟩ := mem_erase.mp mj
    exact lt_of_le_of_ne (le_max' J j m) n
  have sj : J.erase i ⊆ I := (erase_subset ..).trans sub
  have c : 2*(J.erase i).card ≤ ∑ _ ∈ Y, 3*h := by
    rw [← touch_twice (E:=E) (fun j mj ↦ R.pair _ (sj mj)) (fun j mj ↦ R.ground _ (sj mj))]
    exact sum_le_sum fun x mx ↦ (R.incidences sj (sub mi) old x).trans
      ((R.cap i (sub mi) x mx).trans (small i mi).le)
  simp at c
  have g := card_erase_add_one mi
  have v : 2 ≤ Y.card := (R.pair _ (sub mi)).symm.le.trans (card_le_card (R.ground _ (sub mi)))
  have d := Nat.mul_le_mul (show 1 ≤ h by omega) v
  nlinarith only [d,g,c]

theorem Run.high (R : Run E N K C I Y z h a)
    (scale : 2*a+1 ≤ h) (limit : Y.card ≤ 2^p*h)
    (sub : J ⊆ I) (large : ∀ j ∈ J, 3*h ≤ K j) :
    J.card ≤ ((6*p+2)*z+17*h)*Y.card := by
  by_cases nil : J = ∅
  · simp [nil]
  let i := J.max' (nonempty_iff_ne_empty.mpr nil)
  have mi : i ∈ J := max'_mem ..
  have last : ∀ j ∈ J, j ≤ i := fun j mj ↦ le_max' J j mj
  let F := C i
  let W := J \ inside E J F
  have wj : W ⊆ J := sdiff_subset
  have d := R.region (U:=Y) (T:=Y) (t:=i) scale limit (Subset.refl _) (Subset.refl _)
    (wj.trans sub) (fun j m ↦ R.ground j (sub (wj m))) (Cross.restrict E J F)
    (fun j m ↦ large j (wj m)) (fun j m ↦ last j (wj m))
  have spent := d.trans (Nat.add_le_add (fuel_le z h p Y.card)
    (account_start (R.stays i (sub mi)) F))
  have cut := R.mono_charge sub (sub mi) last F
  have tot : W.card + (inside E J F).card = J.card := card_sdiff_add_card_eq_card (filter_subset ..)
  have b : mono (N i) F Y ≤ z*K i + 6*(h*h) := R.budget i (sub mi)
  have bound := R.bound i (sub mi)
  have u := Nat.mul_le_mul_left z bound
  have v := Nat.mul_le_mul_left h ((large i mi).trans bound)
  have e := Nat.mul_le_mul (show 1 ≤ h by omega) (show 2 ≤ Y.card by have := large i mi; omega)
  nlinarith only [spent,cut,tot,b,u,v,e]

/-- The degree scale is taken from the full nested graphs, whether or
not an edge in those graphs occurs as a mark. -/
theorem Run.adaptive (R : Run E N K C I Y z h a)
    (scale : 2*a+1 ≤ h) (limit : Y.card ≤ 2^p*h) :
    I.card ≤ ((6*p+2)*z+19*h)*Y.card := by
  have b := R.low scale (filter_subset (fun i ↦ K i < 3*h) I) (fun j m ↦ (mem_filter.mp m).2)
  have c := R.high scale limit (filter_subset (fun i ↦ ¬K i < 3*h) I)
    (fun j m ↦ le_of_not_gt (mem_filter.mp m).2)
  have g := card_filter_add_card_filter_not (s:=I) (fun i ↦ K i < 3*h)
  nlinarith only [g,b,c]

#print axioms Run.adaptive

end Cerny117
