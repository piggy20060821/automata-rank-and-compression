/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WindowScale182

/-!
# A finite exact rank rate after paying the initial intercept once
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

/-- An additive intercept can be removed by a rank minimizer reached from P. -/
theorem remove_debt (sp : 0 < s)
    (loss : ∀ u : List A, (P.card:ℝ) - (go δ P u).card ≤ e+s*u.length) :
    ∃ u : List A, s*u.length ≤ e ∧ (P.card:ℝ) - (go δ P u).card ≤ 2*e ∧
      Hard δ (go δ P u) (2*s) := by
  obtain ⟨u,opt⟩ := cheapest (go δ P) (fun Z ↦ (Z.card:ℝ))
    (show 0 ≤ 2*s by positivity)
  have base := opt []
  rw [go_nil,List.length_nil,Nat.cast_zero] at base
  have h : s*u.length ≤ e := by linarith only [base,loss u]
  refine ⟨u,h,by linarith only [h,loss u],?_⟩
  intro v
  have outer := opt (u++v)
  rw [go_append,List.length_append,Nat.cast_add] at outer
  linarith only [outer]

/-- The intercept used by the rank-window estimate is at most six prices of the initial
clock. Both the final rank and the new prefix clock remain explicit. -/
theorem sharpen (sp : 0 < s) (cost : (p.length:ℝ) ≤ D)
    (loss : ∀ u : List A, ((out δ p).card:ℝ) - (go δ (out δ p) u).card ≤
      6*s*D+s*u.length) :
    ∃ v : List A, (v.length:ℝ) ≤ 7*D ∧
      ((out δ p).card:ℝ) - (out δ v).card ≤ 12*s*D ∧ Hard δ (out δ v) (2*s) := by
  obtain ⟨u,t,h,k⟩ := remove_debt sp loss
  have b : (u.length:ℝ) ≤ 6*D := by
    apply le_of_mul_le_mul_left _ sp
    linarith only [t]
  refine ⟨p++u,?_,?_,?_⟩
  · rw [List.length_append,Nat.cast_add]
    linarith only [cost,b]
  · rw [out_append]
    linarith only [h]
  rwa [out_append]

#print axioms remove_debt
#print axioms sharpen

end Cerny182.Window
