/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PeakStep178

/-!
# A large mark in the discrepancy forces mass on the other changed positions
-/

@[expose] public section

noncomputable section

namespace Cerny178.Peak

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ}

def changed (δ : A → Q → Q) (b : A) (t v : List A) (y : Q) : Finset Q :=
  univ.filter fun z ↦ ¬ (run δ (t++v) z = y ↔ run δ (t++v) (ret (δ b) z) = y)

theorem changed_ne (c : Gap δ b t v y) : (changed δ b t v y).Nonempty := by
  obtain ⟨i,hi⟩ := c.some_diff
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem gap_balance (nn : 0 ≤ g) (hi : i ∈ changed δ b t v y) :
    g i ≤ |virtualAt δ (ret (δ b)) g (t++v) y - act δ (t++v) g y| +
      ∑ j ∈ (changed δ b t v y).erase i, g j := by
  let Z := changed δ b t v y
  let d (j : Q) :=
    (if run δ (t++v) (ret (δ b) j) = y then g j else 0) -
    (if run δ (t++v) j = y then g j else 0)
  have weight (j : Q) (m : j ∈ Z) : |d j| = g j := by
    have diff := (mem_filter.mp m).2
    by_cases a : run δ (t++v) j = y
    · have qa : run δ (t++v) (ret (δ b) j) ≠ y := fun q ↦ diff (iff_of_true a q)
      simp [d,a,qa,abs_of_nonneg (nn j)]
    have qa : run δ (t++v) (ret (δ b) j) = y := by
      by_contra neg
      exact diff (iff_of_false a neg)
    simp [d,a,qa,abs_of_nonneg (nn j)]
  have eq : (∑ j ∈ Z,d j) = (∑ j,d j) := by
    apply sum_subset (subset_univ _)
    intro z _ hz
    have yes : run δ (t++v) z = y ↔ run δ (t++v) (ret (δ b) z) = y := by
      by_contra bad
      exact hz (mem_filter.mpr ⟨mem_univ _,bad⟩)
    unfold d
    rw [if_congr yes.symm rfl rfl,sub_self]
  rw [virtualAt,act_apply,← sum_sub_distrib]
  change _ ≤ |∑ j,d j| + ∑ j ∈ Z.erase i,g j
  rw [← eq,← weight i hi]
  have a : d i = (∑ j ∈ Z,d j) - (∑ j ∈ Z.erase i,d j) := by
    rw [← add_sum_erase _ d hi,add_sub_cancel_right]
  calc
    _ ≤ |∑ j ∈ Z,d j| + |∑ j ∈ Z.erase i,d j| := by
      conv_lhs => rw [a]
      exact abs_sub _ _
    _ ≤ _ := add_le_add le_rfl ((abs_sum_le_sum_abs ..).trans_eq
      (sum_congr rfl fun j m ↦ weight j (mem_of_mem_erase m)))

theorem gap_error (c : Gap δ b t v y) (len : t.length ≤ 2*Fintype.card Q)
    (s : Silent δ v y f x (rate H n) e) (size : Fintype.card Q = n)
    (pos : 0 < n) (budget : 4 ≤ H) (pb : 0 < β) (tiny : 512*H*n*e^2 < β^2)
    (u : List A) :
    rate H n ^ u.length *
      |virtualAt δ (ret (δ b)) (act δ u f) (t++v) y - act δ (t++v) (act δ u f) y| ≤
        β/4 := by
  let r := rate H n
  let d := virtualAt δ (ret (δ b)) (act δ u f) (t++v) y - act δ (t++v) (act δ u f) y
  have ph : 1 ≤ H := by omega
  obtain ⟨hr,hu⟩ := good_discount pos ph
  have h := c.weighted s hr hu u
  rw [List.append_assoc,act_cat] at h
  let L := 2 * (∑ a ∈ periods (δ b), a) + t.length
  have le : L ≤ H*n := by
    have q := periods_sum (δ b)
    apply le_trans _ (Nat.mul_le_mul_right n budget)
    unfold L
    omega
  have bound : (r^u.length * |d|)^2 ≤ 32*H*n*e^2 := by
    apply rational_price pos ph le
    change (r^u.length*|d|)^2 * (1-r^2) * (r^L)^2 ≤ _
    convert h using 1
    unfold L d r rate
    rw [mul_pow,sq_abs]
    simp only [pow_add]
    ring
  change r^u.length * |d| ≤ β/4
  nlinarith only [bound,tiny,pb]

theorem gap_pressure (c : Gap δ b t v y) (len : t.length ≤ 2*Fintype.card Q)
    (s : Silent δ v y f x (rate H n) e) (size : Fintype.card Q = n)
    (pos : 0 < n) (budget : 4 ≤ H) (pb : 0 < β) (tiny : 512*H*n*e^2 < β^2)
    (nn : 0 ≤ f) (hi : i ∈ changed δ b t v y) (u : List A) :
    rate H n ^ u.length * act δ u f i ≤ β/4 +
      rate H n ^ u.length * ∑ j ∈ (changed δ b t v y).erase i, act δ u f j := by
  have p : 0 < rate H n := (good_discount pos (by omega : 1 ≤ H)).1
  have a := mul_le_mul_of_nonneg_left (gap_balance (act_nonneg δ u nn) hi)
    (pow_nonneg p.le u.length)
  rw [mul_add] at a
  exact a.trans (add_le_add (gap_error c len s size pos budget pb tiny u) le_rfl)

#print axioms gap_pressure

end Cerny178.Peak
