/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkPaths179

/-!
# Calibration of the simultaneous visit and mean tests on a longer window
-/

@[expose] public section

noncomputable section

namespace Cerny182.Window

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet Cerny179.Mark
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p : List A} {P : Finset Q} {μ : Cerny179.Mark.Law A} {y : Q}
    {W B D L γ k C e s r d ε N X : ℝ}

/-- W is the power denoted by A in the accompanying paper argument. -/
theorem tune (n : 1 ≤ N) (b : 2 ≤ B) (wide : 8*B^5 ≤ W) (top : W^2 ≤ N) :
    Scale N (2*B/W) (16*B^3/W) (1/B^2) (B/W) (1/(B^4*Real.sqrt N))
      (W/(2048*N*B^9)) := by
  have np : 0 < N := by linarith only [n]
  have b1 : 1 ≤ B := by linarith only [b]
  have bp : 0 < B := by linarith only [b]
  have wp : 0 < W := lt_of_lt_of_le (by positivity) wide
  have ws : W ≤ Real.sqrt N := (Real.le_sqrt wp.le np.le).mpr top
  have wn : W ≤ N := by nlinarith only [top,n,sq_nonneg (W-1)]
  have bw : B^2 ≤ W := (pow_le_pow_right₀ b1 (by decide : 2 ≤ 5)).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans wide)
  refine ⟨by positivity,by positivity,by positivity,by positivity,by positivity,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_⟩
  · field_simp
    exact ws.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ b1))
  · ring_nf
    exact le_rfl
  · field_simp
    exact (show 2*B ≤ B^2 by nlinarith only [b]).trans bw
  · field_simp
    nlinarith only [wn,np,b]
  · exact le_of_eq (by field_simp)
  · field_simp
    exact wide
  · rw [div_pow,mul_pow,Real.sq_sqrt np.le]
    field_simp
    norm_num
  · field_simp
    nlinarith only [np,b,wn]
  · field_simp
    linarith only [n]

#print axioms tune

end Cerny182.Window
