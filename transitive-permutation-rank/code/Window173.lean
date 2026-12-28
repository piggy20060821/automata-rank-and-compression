/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Profile173

/-!
# Quadratic improvement from nested budgets
-/

@[expose] public section

noncomputable section

namespace Cerny173.Scale

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {R X : Finset Q} {p z : List A} {n k L e c U V W T d a : ℕ}
    {ρ γ : ℝ}

/-- A normalized rank difference. The reference denominator B stays fixed. -/
def gap (δ : A → Q → Q) (B U V : ℕ) : ℝ :=
  3*((best δ U:ℝ) - best δ V) / best δ B

variable {B J I : ℕ}

theorem gap_add (δ : A → Q → Q) (B I J K : ℕ) :
    gap δ B I J + gap δ B J K = gap δ B I K := by
  unfold gap
  rw [← add_div]
  ring

theorem gap_nn (δ : A → Q → Q) (B : ℕ) (ij : I ≤ J) : 0 ≤ gap δ B I J := by
  have h := sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr (best_anti δ ij))
  unfold gap
  positivity

theorem gap_small (δ : A → Q → Q) (au : a ≤ U) (vb : V ≤ B)
    (narrow : 300*(best δ a - best δ B) ≤ best δ B) :
    gap δ B U V ≤ 1/100 := by
  by_cases h : 0 < best δ B
  · have l : 300 * ((best δ a:ℝ)-best δ B) ≤ best δ B := by
      have z : 300*best δ a ≤ best δ B + 300*best δ B := by omega
      have r : 300*(best δ a:ℝ) ≤ best δ B + 300*(best δ B:ℝ) := by exact_mod_cast z
      linarith
    have c : (best δ U:ℝ) ≤ best δ a := Nat.cast_le.mpr (best_anti δ au)
    have d : (best δ B:ℝ) ≤ best δ V := Nat.cast_le.mpr (best_anti δ vb)
    unfold gap
    rw [div_le_iff₀ (by positivity)]
    linarith
  simp [gap,Nat.eq_zero_of_not_pos h]

theorem gap_unit [Nonempty Q] (δ : A → Q → Q) (h : 0 < gap δ B I J) :
    1 ≤ (Fintype.card Q:ℝ) * gap δ B I J := by
  have pos : 0 < (best δ B:ℝ) := Nat.cast_pos.mpr (best_pos ..)
  have hn := best_bound δ B
  have diff : best δ J < best δ I := by
    by_contra! bad
    have c : (best δ I:ℝ) ≤ best δ J := Nat.cast_le.mpr bad
    exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr c)) pos.le) h
  have dif : (best δ J:ℝ) + 1 ≤ best δ I := by exact_mod_cast diff
  have ni : (best δ B:ℝ) ≤ Fintype.card Q := Nat.cast_le.mpr hn
  unfold gap
  rw [← mul_div_assoc,le_div_iff₀ pos,one_mul]
  exact ni.trans (by
    have p : 0 ≤ (Fintype.card Q:ℝ) := by positivity
    nlinarith only [p,mul_le_mul_of_nonneg_left dif p])

theorem gap_step [Nonempty Q] (sc : TransitiveAction δ) (ut : U ≤ T) (tv : T ≤ V)
    (vw : V ≤ W) (wb : W ≤ B)
    (hu : 2*U + 2*(Fintype.card Q)^2 ≤ T)
    (hv : 2*V + 3*U + 2*(Fintype.card Q)^2 ≤ W) :
    gap δ B T V ≤ gap δ B V W + gap δ B U W ^ 2 := by
  have pos : 0 < (best δ B:ℝ) := Nat.cast_pos.mpr (best_pos ..)
  have hbw : (best δ B:ℝ) ≤ best δ W := Nat.cast_le.mpr (best_anti δ wb)
  have huW := best_anti δ ((ut.trans tv).trans vw)
  have h := profile sc hu hv
  have hh : (best δ W:ℝ) * ((best δ T:ℝ)+best δ W) ≤
      best δ W * (2*(best δ V:ℝ)) + 3*((best δ U:ℝ) - best δ W)^2 := by
    have z : (best δ W:ℝ) * ((best δ T:ℝ)+best δ W) ≤
        best δ W * (2*(best δ V:ℝ)) + 3*(((best δ U-best δ W:ℕ):ℝ))^2 := by
      exact_mod_cast h
    rwa [Nat.cast_sub huW] at z
  have final : (best δ B:ℝ) * (best δ T + (best δ W:ℝ) - 2*best δ V) ≤
      3*((best δ U:ℝ)-best δ W)^2 := by
    by_cases hs : 0 ≤ best δ T + (best δ W:ℝ) - 2*best δ V
    · exact (mul_le_mul_of_nonneg_right hbw hs).trans (by linarith only [hh])
    exact (mul_nonpos_of_nonneg_of_nonpos pos.le
      (le_of_not_ge hs)).trans (by positivity)
  unfold gap
  field_simp
  linarith only [final]

#print axioms gap_step

end Cerny173.Scale
