/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mixed177

/-!
# Observation-periodic behaviour on the actual image of a power
-/

@[expose] public section

noncomputable section

namespace Cerny178

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124
open Cerny177 Cerny177.Waves Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f : Q → ℝ} {K L H M j h : ℕ}

open Function

/-- Periodicity is required only through a single terminal and output. -/
def Repeats (δ : A → Q → Q) (b : A) (v : List A) (y : Q) (z : Q) :=
  ∀ t : List A, run δ (t++v) z = y ↔ run δ (t++v) (ret (δ b) z) = y

def Stable (δ : A → Q → Q) (b : A) (v : List A) (y : Q) (h : ℕ) :=
  ∀ z ∈ out δ (List.replicate h b), Repeats δ b v y z

theorem Stable.reading (a : Stable δ b v y h) (u t : List A) (f : Q → ℝ)
    (big : h ≤ j) :
    virtualAt δ (ret (δ b)) (act δ u f) (List.replicate j b ++ (t++v)) y =
      act δ (u++List.replicate j b++t++v) f y := by
  simp only [List.append_assoc]
  rw [act_cat,act_apply,virtualAt]
  apply sum_congr rfl
  intro z _
  have mem : (δ b)^[j] z ∈ out δ (List.replicate h b) := by
    refine mem_go.mpr ⟨(δ b)^[j-h] z,mem_univ _,?_⟩
    rw [reps,← iterate_add_apply,Nat.add_sub_of_le big]
  rw [run_cat,comp_apply,comp_apply,reps,reps,ret_comm]
  exact if_congr (a _ mem t).symm rfl rfl

theorem virtual_signal (δ : A → Q → Q) (b : A) (w : List A)
    (f : Q → ℝ) (y : Q) (K : ℕ) :
    Signal (periods (δ b)) (fun i ↦ virtualAt δ (ret (δ b)) f
      (List.replicate (K*i) b ++ w) y) := by
  unfold virtualAt
  apply signals univ (fun z j ↦ if run δ (List.replicate (K*j) b ++ w)
    (ret (δ b) z) = y then f z else 0)
  intro z _
  apply signal_of_repeat (mem_periods (ret_periodic (δ b) z))
  intro i
  rw [Nat.mul_add,List.replicate_add,List.append_assoc,run_cat,comp_apply,reps,
    iterate_mul]
  have fixed := isPeriodicPt_minimalPeriod (δ b) (ret (δ b) z)
  rw [show ((δ b)^[K])^[minimalPeriod (δ b) (ret (δ b) z)] (ret (δ b) z) =
      ret (δ b) z from fixed.iterate K]

/-- A physical orbit can have long tails, but observation of powers suffices. -/
theorem Stable.discount (a : Stable δ b v y h)
    (s : Silent δ v y f x r e) (hr : 0 < r) (hu : r < 1)
    (pk : 0 < K) (hk : h ≤ K) (u t : List A) :
    (r^(2*K*(∑ d ∈ periods (δ b),d) + u.length + t.length) *
      (virtualAt δ (ret (δ b)) (act δ u f) (t++v) y -
        act δ (u++t++v) f y))^2 * (1-(r^K)^2) ≤ 4*e^2 := by
  let j := u.length + t.length
  let z := act δ (u++t++v) f y
  let g (i : ℕ) := (virtualAt δ (ret (δ b)) (act δ u f)
    (List.replicate (K*i) b ++ (t++v)) y - z)*r^j
  have main : Signal (periods (δ b)) g :=
    ((virtual_signal δ b (t++v) (act δ u f) y K).sub
      (signal_const ⟨_,mem_periods (ret_periodic (δ b) y)⟩ z)).mul_const _
  have small (i : ℕ) : |g (i+1)| * (r^K)^(i+1) ≤ 2*e := by
    unfold g z
    have hki : h ≤ K*(i+1) := hk.trans (Nat.le_mul_of_pos_right K (Nat.succ_pos _))
    rw [abs_mul,abs_of_nonneg (pow_nonneg hr.le _),mul_assoc,← pow_mul,← pow_add,
      a.reading _ _ _ hki]
    have q := s.pair hr hu.le (u++t) (u++List.replicate (K*(i+1)) b++t)
      (by simp only [List.length_append,List.length_replicate];omega)
    rw [show j+K*(i+1) = (u++List.replicate (K*(i+1)) b++t).length by
      simp only [j,List.length_append,List.length_replicate];omega]
    exact q
  have ht := main.weighted (positive_periods _) (pow_pos hr K) (pow_lt_one₀ hr.le hu pk.ne') small
  simp only [g,z,j,Nat.mul_zero,List.replicate_zero,List.nil_append,← pow_mul r K] at ht
  rw [Nat.mul_left_comm K 2,← Nat.mul_assoc] at ht
  simp only [pow_add] at ht ⊢
  convert ht using 1 <;> ring

#print axioms Stable.discount

end Cerny178
