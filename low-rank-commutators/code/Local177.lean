/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import AllWords177
public import Mathlib.Analysis.Real.Sqrt

/-!
# An arbitrary avoiding prefix and its final exposed block
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w t : List A} {b : A} {y z p q : Q} {f : Q → ℝ} {h : Q → Q} {P : Finset ℕ}
    {r e x β : ℝ} {L : ℕ}

variable {K M H n : ℕ} {l : List A} {B : Finset Q}

open Function

theorem no_ghost (one : 0 < K) (dark : ∀ z, run δ (l++t++v) z ≠ y) (f : Q → ℝ) :
    virtualAt δ (clock (run δ l) K) f (t++v) y = 0 := by
  apply sum_eq_zero
  intro z _
  apply ite_eq_right
  obtain ⟨i,hi⟩ := clock_in_range (run δ l) K z
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero one.ne'
  rw [hi,hk,iterate_succ_apply']
  have q := dark ((run δ l)^[k] i)
  rwa [List.append_assoc,run_cat,comp_apply] at q

theorem true_loss (sc : TransitiveAction δ) (nn : 0 ≤ f)
    (mass_floor : β * Fintype.card Q ≤ mass f) (live : ∃ z, run δ (t++v) z = y) :
    ∃ u : List A, u.length ≤ Fintype.card Q ∧ β ≤ act δ (u++t++v) f y := by
  obtain ⟨i,hi⟩ := live
  obtain ⟨u,lu,at_i⟩ := route sc nn mass_floor i
  refine ⟨u,lu,at_i.trans ?_⟩
  rw [List.append_assoc, act_cat, act_apply δ (t++v)]
  have q := single_le_sum (s := univ) (f := fun x ↦
    if run δ (t++v) x = y then act δ u f x else 0)
    (fun x _ ↦ by split; exact act_nonneg δ u nn x; exact le_rfl) (mem_univ i)
  rw [ite_eq_left hi] at q
  exact q

theorem local_price (sc : TransitiveAction δ) (nn : 0 ≤ f) (pb : 0 ≤ β)
    (mass_floor : β * Fintype.card Q ≤ mass f) (s : Silent δ v y f x r e)
    (hr : 0 < r) (hu : r < 1) (live : ∃ z, run δ (t++v) z = y)
    (dark : ∀ z, run δ (l++t++v) z ≠ y) (one : 0 < K)
    (small : B.card ≤ K) (cover : ∀ z ∉ B, z ∈ periodicPts (run δ l))
    (hm : 0 < M) (le : K*l.length ≤ M) :
    β^2 * (1-r^2) * (r^(4*M*Fintype.card Q))^2 ≤ loss K * (4*e^2) := by
  obtain ⟨u,lu,hit⟩ := true_loss sc nn mass_floor live
  have visible : ∃ z, run δ v z = y := by
    obtain ⟨i,hi⟩ := live
    exact ⟨run δ t i, by rwa [run_cat,comp_apply] at hi⟩
  have q := s.all_columns hr hu hm le small cover visible lu t
  rw [no_ghost one dark, sub_zero] at q
  rw [mul_right_comm, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pb hit 2)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_one₀ hr.le hu.le)))) q

/-- Only the final change to an empty column needs to use the controlled word.
All other letters of the action are unrestricted. -/
theorem local_scale (sc : TransitiveAction δ) (nn : 0 ≤ f) (pb : 0 ≤ β)
    (mass_floor : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x (1 - 1/(2*H*n:ℝ)) e)
    (live : ∃ z, run δ (t++v) z = y) (dark : ∀ z, run δ (l++t++v) z ≠ y)
    (one : 1 ≤ K) (small : B.card ≤ K) (cover : ∀ z ∉ B, z ∈ periodicPts (run δ l))
    (hm : 0 < M) (le : K*l.length ≤ M)
    (size : Fintype.card Q = n) (pos : 0 < n) (budget : 4*M ≤ H) :
    β^2 ≤ 32*(loss K : ℝ)*H*n*e^2 := by
  have ph : 1 ≤ H := by omega
  obtain ⟨hr,hu⟩ := good_discount pos ph
  have q := local_price sc nn pb mass_floor s hr hu live dark one small cover hm le
  rw [size] at q
  let a := Real.sqrt (loss K) * e
  have aa : a^2 = (loss K : ℝ) * e^2 := by
    unfold a
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have t := rational_price (β := β) (e := a) pos ph (Nat.mul_le_mul_right n budget)
    (by rw [aa]; exact q.trans_eq (by ring))
  rw [aa] at t
  exact t.trans_eq (by ring)

#print axioms local_price
#print axioms local_scale

end Cerny177.Waves
