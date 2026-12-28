/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Increment195

/-!
# The logarithmic coefficient of a joint test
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

variable {k : ℕ}

def moduli (k : ℕ) : Set ℝ :=
  (fun z : ℝ ↦ (1-z)^k / (-Real.log z)) '' Set.Ioo 0 1

def coeff (k : ℕ) : ℝ := sSup (moduli k)

theorem coeff_le_one (hk : 1 ≤ k) : (1:ℝ) ∈ upperBounds (moduli k) := by
  rintro _ ⟨z,⟨zp,zu⟩,rfl⟩
  have pos := neg_pos.mpr (Real.log_neg zp zu)
  rw [div_le_iff₀ pos,one_mul]
  have p := pow_le_pow_of_le_one (sub_nonneg.mpr zu.le) (sub_le_self 1 zp.le) hk
  rw [pow_one] at p
  linarith only [p,Real.log_le_sub_one_of_pos zp]

theorem log_rate (hk : 1 ≤ k) {y x : ℝ} (hy : 0 < y) (hs : y < x) :
    (1-y/x)^k ≤ coeff k * (Real.log x - Real.log y) := by
  have hp := hy.trans hs
  have lo := div_pos hy hp
  have hi := (div_lt_one hp).mpr hs
  have v := le_csSup (s := moduli k) ⟨1,coeff_le_one hk⟩
    (show (1-y/x)^k / (-Real.log (y/x)) ∈ moduli k from
      ⟨y/x,⟨lo,hi⟩,rfl⟩)
  rw [div_le_iff₀ (neg_pos.mpr (Real.log_neg lo hi)),
    Real.log_div hy.ne' hp.ne',neg_sub] at v
  exact v

theorem coeff_pos (hk : 1 ≤ k) : 0 < coeff k := by
  have e := log_rate hk (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) < 2 by norm_num)
  rw [Real.log_one,sub_zero] at e
  have p : (0:ℝ) < (1-1/2:ℝ)^k := pow_pos (by norm_num) _
  exact pos_of_mul_pos_left (p.trans_le e) (Real.log_nonneg (by norm_num))

#print axioms log_rate

end Play

end Cerny195
