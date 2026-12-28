/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Capture195

/-!
# A logarithmic potential for arbitrary minimum rank
-/

@[expose] public section

noncomputable section

namespace Cerny195

open Finset Cerny104 Cerny105 Cerny137
open scoped Classical

namespace Play

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {u v w a : List A} {P R S T : Finset Q} {x y : Q}
    {γ t b c h : ℝ} {p : I → ℝ} {Y : I → Finset Q} {W : I → List A}

variable {k s t : ℕ}

def tailPrice (k s : ℕ) : ℝ :=
  if s = 0 then 0 else 1 + coeff k * Real.log s

theorem tail_at (hk : 1 ≤ k) (ts : t < s) (big : min k s ≤ s-t) :
    tailPrice k t + (s-t).choose (min k s) / (s.choose (min k s):ℝ) ≤ tailPrice k s := by
  have sp : 0 < s := by omega
  unfold tailPrice
  rw [ite_eq_right sp.ne']
  by_cases tz : t = 0
  · rw [ite_eq_left tz,tz,Nat.sub_zero,zero_add,
      div_self (Nat.cast_pos.mpr (Nat.choose_pos (min_le_right ..))).ne']
    exact le_add_of_nonneg_right (mul_nonneg (coeff_pos hk).le
      (Real.log_nonneg (by exact_mod_cast sp)))
  have tp : 0 < t := by omega
  have ks : k ≤ s := by omega
  rw [min_eq_left ks] at big
  rw [ite_eq_right tz,min_eq_left ks]
  have e := binomial_price big (Nat.sub_le _ _) sp
  have h := log_rate hk (Nat.cast_pos.mpr tp) (Nat.cast_lt.mpr ts)
  rw [Nat.cast_sub ts.le,sub_div,div_self (Nat.cast_pos.mpr sp).ne'] at e
  linarith only [e,h]

#print axioms tail_at

end Play

end Cerny195
