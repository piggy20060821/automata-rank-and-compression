/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import SupportClip178

/-!
# Perspective of a nonnegative conditional reading
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

/-- Marker mass times a convex Huber cost of the conditional reading. -/
def view (τ F C : ℝ) := F * huber τ (C/F)

/-- Supporting linear form of the perspective at slope b. -/
def line (τ b F C : ℝ) := b*C - τ*b^2/2*F

/-- Deficit above the supporting line. -/
def gap (τ b F C : ℝ) := view τ F C - line τ b F C

variable {F C : ℝ}

theorem ratio_slope (tp : 0 < τ) (fl : 0 ≤ F) (cl : 0 ≤ C) :
    0 ≤ clipSlope τ (C/F) ∧ clipSlope τ (C/F) ≤ 1 :=
  ⟨le_max_of_le_right (le_min zero_le_one (div_nonneg (div_nonneg cl fl) tp.le)),
    (slope_range ..).2⟩

theorem view_nn (tp : 0 < τ) (fl : 0 ≤ F) (C : ℝ) : 0 ≤ view τ F C :=
  mul_nonneg fl (huber_pos tp _)

theorem view_le (tp : 0 < τ) (fl : 0 ≤ F) (cl : 0 ≤ C) : view τ F C ≤ C := by
  rcases fl.eq_or_lt with z|p
  · simpa [view,← z] using cl
  have h := mul_le_mul_of_nonneg_left (huber_le tp (C/F)) fl
  rwa [abs_of_nonneg (div_nonneg cl fl),mul_div_cancel₀ _ p.ne'] at h

theorem view_line (z : F = 0 → C = 0) :
    view τ F C = line τ (clipSlope τ (C/F)) F C := by
  by_cases p : F = 0
  · simp [view,line,p,z p]
  rw [view,huber,line,mul_sub,← mul_assoc,mul_comm F,mul_assoc,mul_div_cancel₀ _ p]
  ring

theorem line_le (tp : 0 < τ) (fl : 0 ≤ F) (z : F = 0 → C = 0)
    (bl : 0 ≤ b) (bu : b ≤ 1) : line τ b F C ≤ view τ F C := by
  by_cases p : F = 0
  · simp [view,line,p,z p]
  have e := mul_le_mul_of_nonneg_left
    (Cerny175.Grid.support tp (by linarith : -1 ≤ b) bu (C/F)) fl
  rw [mul_sub,← mul_assoc,mul_comm F,mul_assoc,mul_div_cancel₀ _ p,
    mul_comm F (τ*b^2/2)] at e
  exact e

theorem gap_nn (tp : 0 < τ) (fl : 0 ≤ F) (z : F = 0 → C = 0)
    (bl : 0 ≤ b) (bu : b ≤ 1) : 0 ≤ gap τ b F C :=
  sub_nonneg.mpr (line_le tp fl z bl bu)

theorem small_gap (tp : 0 < τ) (fp : 0 < F) (cl : 0 ≤ C) (h : C/F ≤ τ) (b : ℝ) :
    2*τ*gap τ b F C = F*(C/F-τ*b)^2 := by
  have h₁ : clipSlope τ (C/F) = C/F/τ := by
    have hi : C/F/τ ≤ 1 := (div_le_iff₀ tp).mpr (by linarith only [h])
    have lo : -1 ≤ C/F/τ := (by norm_num : (-1:ℝ) ≤ 0).trans (by positivity)
    rw [clipSlope,min_eq_right hi,max_eq_right lo]
  rw [gap,view,huber,h₁,line]
  field_simp
  ring

#print axioms small_gap

end Cerny179.Mark
