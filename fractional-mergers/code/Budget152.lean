/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Active152

/-!
# Selecting the difference factors with a uniform finite budget
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny149 Cerny151 Function

open scoped Classical
universe uQ
variable {Q : Type uQ} {p : Q → Q} {x y : Q} {I : Finset (Finset Q)}
    {C R X Y Z P : Finset Q} {D U V : Finset ℕ} {m t s j i k n l L h W K : ℕ}

variable [Fintype Q]

omit [Fintype Q] in
theorem lane_sum (h : U ⊆ X.image (minimalPeriod p)) (f : Q → ℕ) :
    (∑ i ∈ U, ∑ x ∈ lane p X i, f x) ≤ ∑ x ∈ X, f x := by
  refine (sum_le_sum_of_subset h).trans ?_
  exact (sum_fiberwise_of_maps_to (fun _ a ↦ mem_image_of_mem (minimalPeriod p) a) f).le

omit [Fintype Q] in
theorem cost_bound (b : ∀ j < 2*n, (R.filter (fun x ↦ lit I (p^[j] x))).card ≤ W) :
    ∑ x ∈ live p I R, cost p I n x ≤ 2*n*W := by
  refine (sum_le_sum_of_subset
    (show live p I R ⊆ R from filter_subset ..)).trans ?_
  unfold cost
  rw [swap_count (fun x j ↦ lit I (p^[j] x))]
  simpa only [card_range,smul_eq_mul] using sum_le_card_nsmul (range (2*n))
    (fun j ↦ (R.filter (fun x ↦ lit I (p^[j] x))).card) W (fun j e ↦ b j (mem_range.mp e))

theorem busy_size (nn : Fintype.card Q ≤ n) (pos : 0 < n)
    (b : ∀ j < 2*n, (R.filter (fun x ↦ lit I (p^[j] x))).card ≤ W) :
    (busy p (live p I R) L).card ≤ 2*W*L := by
  let T := busy p (live p I R) L
  have u : T ⊆ (live p I R).image (minimalPeriod p) := filter_subset ..
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = ∑ _ ∈ T, n := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ i ∈ T, (∑ x ∈ lane p (live p I R) i, cost p I n x)*L :=
      sum_le_sum (fun i m ↦ lanes_cost nn m)
    _ ≤ 2*n*W*L := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_right L ((lane_sum u _).trans (cost_bound b))
    _ = _ := by ring

def factors (p : Q → Q) (I : Finset (Finset Q)) (R : Finset Q) (L : ℕ) : List ℕ :=
  1 :: (busy p (live p I R) L).toList

omit [Fintype Q] in
theorem factors_pos (j : ℕ) (m : j ∈ factors p I R L) : 0 < j := by
  rcases List.mem_cons.mp m with rfl|a
  · exact Nat.one_pos
  obtain ⟨x,h,rfl⟩ := mem_image.mp (busy_mem.mp (mem_toList.mp a)).1
  exact minimalPeriod_pos_of_mem_periodicPts (live_mem.mp h).2.1

theorem factors_sum (p : Q → Q) (I : Finset (Finset Q)) (R : Finset Q) (L : ℕ) :
    (factors p I R L).sum ≤ 1 + Fintype.card Q := by
  rw [factors,List.sum_cons,sum_toList]
  apply Nat.add_le_add_left
  exact (sum_le_sum_of_subset (filter_subset ..)).trans (periods_sum p (live p I R))

theorem factors_count (nn : Fintype.card Q ≤ n) (pos : 0 < n)
    (b : ∀ j < 2*n, (R.filter (fun x ↦ lit I (p^[j] x))).card ≤ W) :
    (factors p I R L).length ≤ 2*W*L+1 := by
  rw [factors,List.length_cons,length_toList]
  exact Nat.succ_le_succ (busy_size nn pos b)

omit [Fintype Q] in
theorem cyclic_off [DecidableEq Q] (c : C ∈ I) (m : x ∈ R) (cyl : x ∈ periodicPts p)
    (free : x ∉ skip p (live p I R) L) (t : ℕ) :
    rows p (factors p I R L) t C x = 0 := by
  by_cases h : ∃ j : ℕ, lit I (p^[j] x)
  · have v : x ∈ live p I R := live_mem.mpr ⟨m,cyl,h⟩
    have y : minimalPeriod p x ∈ busy p (live p I R) L := by
      by_contra e
      exact free (mem_filter.mpr ⟨v,e⟩)
    have r := isPeriodicPt_minimalPeriod p (p^[t] x)
    rw [period_iter cyl] at r
    exact cut_period (List.mem_cons_of_mem 1 (mem_toList.mpr y)) r
  apply cut_eq_zero
  intro j _
  rw [← iterate_add_apply]
  have no : p^[j+t] x ∉ C := fun w ↦ h ⟨_,C,c,w⟩
  simp [ones,no]

#print axioms cyclic_off
#print axioms factors_count

end Cerny152
