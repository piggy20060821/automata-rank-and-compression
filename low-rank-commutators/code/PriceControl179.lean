/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Weighted177

/-!
# Curvature with a separate price for every observation
-/

@[expose] public section

noncomputable section

namespace Cerny179

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}

namespace Priced

variable {I : Type*} {R : Finset I} {q zeta price : I → ℝ}

/-- The tangent estimate only needs a bound after rescaling all the
deviations by one common scalar. The normalizing costs vary with i. -/
theorem priced_control (tp : 0 < τ) (close : |x| ≤ τ/2)
    (nn : 0 ≤ n) (ep : 0 < ε)
    (pc : ∀ i ∈ R, 0 < price i) (small : ∀ i ∈ R, ε^2 * price i ≤ τ^2)
    (pq : ∀ i ∈ R, 0 ≤ q i) (sum : ∑ i ∈ R, q i ≤ 1)
    (law : ∀ i ∈ R, (zeta i - a)^2 / price i ≤ 2*n*∑ j ∈ R, q j*(zeta j-a)^2)
    (hit : ∃ i ∈ R, ε^2 * price i ≤ (zeta i - a)^2) :
    ε^2 ≤ 8*n*τ*(rem τ x a + ∑ j ∈ R, q j*rem τ x (zeta j)) := by
  obtain ⟨i,ri,hi⟩ := hit
  obtain ⟨m,rm,top⟩ := R.exists_max_image (fun j ↦ (zeta j-a)^2 / price j) ⟨i,ri⟩
  let M := (zeta m-a)^2 / price m
  have em : ε^2 ≤ M := ((le_div_iff₀ (pc i ri)).mpr hi).trans (top i ri)
  have mp : 0 < M := (sq_pos_of_pos ep).trans_le em
  let h := Real.sqrt (ε^2 / M)
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have heq : h^2 = ε^2 / M := Real.sq_sqrt (by positivity)
  have h1 : h ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [heq,one_pow]
    exact (div_le_one mp).mpr em
  have eq : h^2*M = ε^2 := heq ▸ div_mul_cancel₀ _ mp.ne'
  have fits (j) (rj : j ∈ R) : h * |zeta j-a| ≤ τ := by
    apply le_of_sq_le_sq _ tp.le
    rw [mul_pow,sq_abs]
    have ub : (zeta j-a)^2 ≤ M*price j := (div_le_iff₀ (pc j rj)).mp (top j rj)
    calc
      _ ≤ h^2*(M*price j) := mul_le_mul_of_nonneg_left ub (sq_nonneg h)
      _ = ε^2 * price j := by rw [← mul_assoc,eq]
      _ ≤ _ := small j rj
  have H := sum_le_sum fun j rj ↦ mul_le_mul_of_nonneg_left
    (centre tp close h0 h1 (fits j rj)) (pq j rj)
  simp only [mul_pow, mul_left_comm (q _) (h^2),mul_left_comm (q _) (4*τ),
    ← mul_sum] at H
  simp only [mul_add (q _) (rem τ x a),sum_add_distrib,← sum_mul] at H
  have hs := mul_le_of_le_one_left (rem_pos tp x a) sum
  have Hlaw : M ≤ _ := law m rm
  linarith only [mul_le_mul_of_nonneg_left Hlaw (sq_nonneg h),eq,
    mul_le_mul_of_nonneg_left H (show 0 ≤ 2*n by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ 8*n*τ by positivity)]

#print axioms priced_control

end Priced

end Cerny179
