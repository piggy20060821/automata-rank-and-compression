/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GridValue175
public import DesignWords176

/-!
# A two-point curvature estimate at a third row
-/

@[expose] public section

noncomputable section

namespace Cerny177

open Finset Cerny104 Cerny105 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D : ℝ} {f g : Q → ℝ}

namespace Quiet

theorem centre (tp : 0 < τ) (close : |x| ≤ τ/2) (al : 0 ≤ α) (au : α ≤ 1)
    (small : α * |b-a| ≤ τ) :
    (α*(b-a))^2 ≤ 4*τ*(rem τ x a + rem τ x b) := by
  let h := α*(b-a)/(2*τ)
  have hτ : 2*τ*h = α*(b-a) := mul_div_cancel₀ _ (by positivity)
  have lim : |h| ≤ 1/2 := by
    unfold h
    rw [abs_div,abs_mul,abs_of_nonneg al,abs_of_pos (by positivity : 0 < 2*τ)]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [small]
  obtain ⟨hl,hu⟩ := abs_le.mp lim
  obtain ⟨xl,xu⟩ := abs_le.mp close
  have l : -(1/2) ≤ clipSlope τ x :=
    le_max_of_le_right (le_min (by norm_num) ((le_div_iff₀ tp).mpr (by linarith)))
  have r : clipSlope τ x ≤ 1/2 :=
    max_le (by norm_num) ((min_le_right ..).trans ((div_le_iff₀ tp).mpr (by linarith)))
  have u := support (b:=clipSlope τ x-h) tp (by linarith) (by linarith) a
  have v := support (b:=clipSlope τ x+h) tp (by linarith) (by linarith) b
  have h1 : h*(b-a)-τ*h^2 ≤ rem τ x a + rem τ x b := by
    unfold rem
    unfold huber at u v ⊢
    linarith only [u,v]
  have h2 : 4*τ*(h*(b-a)-τ*h^2) = 2*α*(b-a)^2-(α*(b-a))^2 := by
    rw [show (α*(b-a))^2 = (2*τ*h)^2 from (congrArg (·^2) hτ).symm]
    linear_combination 2*(b-a)*hτ
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*τ by positivity),h2,
    mul_nonneg (mul_nonneg al (sub_nonneg.mpr au)) (sq_nonneg (b-a))]

variable {I : Type*} {R : Finset I} {q zeta : I → ℝ}

/-- One centre and one simultaneous design. The oscillation can be arbitrarily
large on individual rows. -/
theorem control (tp : 0 < τ) (close : |x| ≤ τ/2)
    (nn : 0 ≤ n) (ep : 0 < ε) (small : ε ≤ τ)
    (pq : ∀ i ∈ R, 0 ≤ q i) (sum : ∑ i ∈ R, q i ≤ 1)
    (law : ∀ i ∈ R, (zeta i - a)^2 ≤ 2*n*∑ j ∈ R, q j*(zeta j-a)^2)
    (hit : ∃ i ∈ R, ε ≤ |zeta i - a|) :
    ε^2 ≤ 8*n*τ*(rem τ x a + ∑ j ∈ R, q j*rem τ x (zeta j)) := by
  obtain ⟨i,ri,hi⟩ := hit
  obtain ⟨m,rm,top⟩ := R.exists_max_image (fun j ↦ |zeta j-a|) ⟨i,ri⟩
  have em := hi.trans (top i ri)
  have mp := ep.trans_le em
  let h := ε / |zeta m-a|
  have h0 : 0 ≤ h := (div_pos ep mp).le
  have h1 : h ≤ 1 := (div_le_one mp).mpr em
  have eq : h*|zeta m-a| = ε := div_mul_cancel₀ _ mp.ne'
  have bound (j) (rj : j ∈ R) := mul_le_mul_of_nonneg_left
    (centre tp close h0 h1 ((mul_le_mul_of_nonneg_left (top j rj) h0).trans
      (eq.le.trans small))) (pq j rj)
  have H := sum_le_sum bound
  simp only [mul_pow, mul_left_comm (q _) (h^2),mul_left_comm (q _) (4*τ),
    ← mul_sum] at H
  simp only [mul_add (q _) (rem τ x a),sum_add_distrib,← sum_mul] at H
  have nnr := rem_pos tp x a
  have hs := mul_le_of_le_one_left nnr sum
  have a1 := mul_le_mul_of_nonneg_left (law m rm) (sq_nonneg h)
  have a2 : h^2*(zeta m-a)^2 = ε^2 := by rw [← sq_abs (zeta m-a),← mul_pow,eq]
  linarith only [a1,a2,mul_le_mul_of_nonneg_left H (show 0 ≤ 2*n by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ 8*n*τ by positivity)]

#print axioms control

end Quiet

end Cerny177
