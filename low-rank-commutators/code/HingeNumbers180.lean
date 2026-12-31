/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Hinge180

/-!
# A finite contradiction for the common price and time scales
-/

@[expose] public section

noncomputable section

namespace Cerny180.Thin

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open Cerny179.Mark
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x b r g₀ a κ s B D E M V γ ε τ ρ : ℝ} {j n l m H k d K L : ℕ}

variable {u₀ l₀ d₀ K₀ L₀ p₀ N v₀ : ℝ}

/-- The first part ensures a heavy physical label, the second makes payment impossible. -/
theorem arithmetic (gp : 0 < γ) (lp : 1 ≤ l₀) (dp : 1 ≤ d₀) (kp : 1 ≤ K₀)
    (np : 1 ≤ N) (pp : 0 ≤ p₀) (ll : 0 ≤ L₀) (vn : 0 ≤ v₀)
    (gap : N ≤ 2*l₀*(u₀-v₀))
    (time : 1024*l₀^2*d₀*K₀*γ*(p₀+L₀+1) ≤ N)
    (fee : 1024*l₀^2*d₀*K₀^2*γ*(L₀+1) ≤ 1) :
    N*(1/(4*l₀))+γ*(p₀+1) < u₀ ∧
      12*γ*(p₀+L₀+1)+(K₀*N+1)*(γ*(8*L₀+1)) <
        (u₀-v₀)*(1/(8*l₀*d₀*K₀)) := by
  have l := zero_lt_one.trans_le lp
  have d := zero_lt_one.trans_le dp
  have k := zero_lt_one.trans_le kp
  have n := zero_lt_one.trans_le np
  constructor
  · have b : (1:ℝ) ≤ l₀*d₀*K₀ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le lp dp) kp
    have m := mul_le_mul_of_nonneg_right b (show 0 ≤ l₀*γ*(p₀+L₀+1) by positivity)
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4*l₀)
    have e : 4*l₀*(N*(1/(4*l₀))) = N := by field_simp
    rw [mul_add,e]
    linarith only [m,time,n,gap,mul_nonneg l.le vn,mul_nonneg (mul_pos l gp).le ll]
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)]
  have a := one_le_mul_of_one_le_of_one_le kp np
  have step : (K₀*N+1)*(γ*(8*L₀+1)) ≤ 2*K₀*N*(γ*(8*(L₀+1))) := by
    exact mul_le_mul (by linarith only [a]) (mul_le_mul_of_nonneg_left (by linarith) gp.le)
      (by positivity) (by positivity)
  apply lt_of_mul_lt_mul_left _ l.le
  linarith only [time,mul_le_mul_of_nonneg_left fee n.le,n,gap,
    mul_le_mul_of_nonneg_right step (show 0 ≤ l₀^2*d₀*K₀ by positivity)]

#print axioms arithmetic

end Cerny180.Thin
