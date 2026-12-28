/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cover195

/-!
# Exact and upper binomial sampling prices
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

variable {k m n : ℕ} {z : ℝ}

theorem one_out (m k : ℕ) :
    ((m.choose (k+1)):ℝ) * (k+1:ℕ) = (m:ℝ) * (m-1).choose k := by
  have e := Nat.choose_mul (n:=m) (k:=k+1) (s:=1) (by omega)
  rw [Nat.choose_one_right,Nat.choose_one_right,Nat.add_sub_cancel] at e
  exact_mod_cast e

theorem small_sample (hm : k ≤ m) (zz : 0 ≤ z) (z1 : z ≤ 1)
    (hb : (m:ℝ) ≤ z*n) :
    (m.choose k:ℝ) ≤ z^k * n.choose k := by
  induction k generalizing m n with
  | zero => simp
  | succ k ih =>
    have lm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have mn : (m:ℝ) ≤ n := hb.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) z1)
    have n1 : 1 ≤ n := by exact_mod_cast lm.trans mn
    have hb' : ((m-1:ℕ):ℝ) ≤ z * ((n-1:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_sub n1,Nat.cast_one]
      linarith only [hb,z1]
    have e := ih (by omega : k ≤ m-1) hb'
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (k+1:ℕ))
    rw [one_out,mul_assoc,one_out]
    refine (mul_le_mul hb e (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ]
    ring

theorem binomial_price (hk : k ≤ m) (hm : m ≤ n) (hn : 0 < n) :
    (m.choose k : ℝ) / n.choose k ≤ ((m:ℝ)/n)^k := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (hk.trans hm)))]
  apply small_sample hk (by positivity)
  · rw [div_le_iff₀ np,one_mul]
    exact_mod_cast hm
  exact (div_mul_cancel₀ _ np.ne').ge

#print axioms binomial_price

end Play

end Cerny195
