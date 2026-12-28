/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Window173
public import ScalePay176

/-!
# Doubling a rank difference with the first rank error retained
-/

@[expose] public section

noncomputable section

namespace Cerny177.Short

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny173.Scale Cerny176.Traces
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w : List A} {c x b E : ℝ} {a i j k d h m n r K L U V W T B : ℕ}

/-- The same first error can be used at every later comparison. -/
def curve (x : ℝ) := x + 3*x^2

theorem curve_low (x : ℝ) : x ≤ curve x := by
  unfold curve
  linarith only [sq_nonneg x]

theorem curve_high (lo : 0 ≤ x) (hi : x ≤ 1/100) : curve x ≤ 2*x := by
  unfold curve
  nlinarith only [lo,mul_le_mul_of_nonneg_left hi lo]

theorem curve_mono {y : ℝ} (lo : 0 ≤ x) (le : x ≤ y) : curve x ≤ curve y := by
  unfold curve
  linarith only [le,pow_le_pow_left₀ lo le 2]

/-- Multiplying twice the linear inequality by x+y/2 preserves the exact
factor two up to an additive multiple of the early error. -/
theorem curve_step {y : ℝ} (xp : 0 ≤ x) (xy : x ≤ y) (yp : y ≤ 1/100)
    (ep : 0 ≤ E) (step : 2*x ≤ y + y^2 + E) :
    2*curve x ≤ curve y + 2*E := by
  have h := mul_le_mul_of_nonneg_right
    (show 2*x-y ≤ y^2 + E by linarith only [step])
    (show 0 ≤ x+y/2 by linarith only [xp,xy])
  have l := mul_le_mul_of_nonneg_left
    (show x+y/2 ≤ 3/200 by linarith only [xy,yp])
    (show 0 ≤ y^2 + E by positivity)
  unfold curve
  nlinarith only [step,h.trans l,ep,sq_nonneg y]

/-- A clipped comparison at the final budget introduces no extra error
per iteration. -/
theorem scale_error {s : ℕ → ℝ} (hv : V ≤ B) (vl : 0 < V+L) (ep : 0 ≤ E)
    (pos : 0 ≤ s B)
    (cap : ∀ w, V ≤ w → w ≤ B → s w ≤ s B)
    (step : ∀ w, V ≤ w → 2*w+L ≤ B → 2*s w ≤ s (2*w+L) + 2*E) :
    B*s V ≤ 2*((V:ℝ)+L)*s B + 2*B*E := by
  have be : 0 ≤ (B:ℝ)*E := by positivity
  suffices ∀ i w : ℕ, V ≤ w → w ≤ B → B-w ≤ i →
      B*s w ≤ 2*((w:ℝ)+L)*s B + 2*B*E by
    exact this B V le_rfl hv (Nat.sub_le ..)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro w vw wb lim
    by_cases wind : 2*w+L ≤ B
    · have sub : B-(2*w+L) < i := by omega
      have up := ih (B-(2*w+L)) sub (2*w+L) (by omega) wind le_rfl
      push_cast at up
      linarith only [up,mul_le_mul_of_nonneg_left (step w vw wind)
        (show 0 ≤ (B:ℝ) by positivity)]
    have size : (B:ℝ) ≤ 2*((w:ℝ)+L) := by exact_mod_cast (show B ≤ 2*(w+L) by omega)
    linarith only [be,mul_le_mul_of_nonneg_left (cap w vw wb)
      (show 0 ≤ (B:ℝ) by positivity),mul_le_mul_of_nonneg_right size pos]

#print axioms scale_error
#print axioms curve_step

end Cerny177.Short
