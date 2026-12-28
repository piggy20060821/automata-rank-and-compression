/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Coefficient195

/-!
# One reset word from any weighted cover of every k-set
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

variable {k s : ℕ}

def scale (k s : ℕ) : ℝ := coeff k * Real.log s + 2*k*(1-1/(s:ℝ))

theorem base_scale (k : ℕ) : scale k 1 = 0 := by simp [scale]

theorem big_scale (hk : 2 ≤ k) (hs : 2 ≤ s) : 1 ≤ scale k s := by
  have sp : (2:ℝ) ≤ s := by exact_mod_cast hs
  have cn := mul_nonneg (coeff_pos (by omega : 1 ≤ k)).le (Real.log_nonneg
    (by linarith only [sp] : 1 ≤ (s:ℝ)))
  have mb : 1/(s:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) sp
  have kb : 1 ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  unfold scale
  nlinarith only [cn,mb,kb]

theorem correct_scale (hk : 2 ≤ k) : Chain k (scale k) := by
  refine ⟨(base_scale k).ge,?_⟩
  intro s r rp rs big
  rcases le_total k s with kn|nk
  · rw [min_eq_left kn] at big ⊢
    have e := increment_binomial hk rp rs big
    have f := log_rate (by omega : 1 ≤ k) (Nat.cast_pos.mpr rp)
      (Nat.cast_lt.mpr rs)
    unfold scale
    linarith only [e,f]
  rw [min_eq_right nk] at big ⊢
  have er : r = 1 := by omega
  have ss : s - r + 1 = s := by omega
  rw [ss,er,base_scale,Nat.choose_self,Nat.cast_one,div_one,zero_add]
  exact big_scale hk (by omega)

theorem Joint.reset [Fintype Q] (H : Joint δ k p W) (hk : 2 ≤ k)
    (kn : k ≤ Fintype.card Q) :
    ∃ v, (out δ v).card = 1 ∧ (v.length:ℝ) ≤
      (coeff k * Real.log (Fintype.card Q) + 2*k*(1-1/(Fintype.card Q:ℝ))) * bill p W := by
  have h : (univ : Finset Q).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  have e := H.build hk (correct_scale hk) _ h
  rw [card_univ] at e
  exact e

#print axioms Joint.reset

end Play

end Cerny195
