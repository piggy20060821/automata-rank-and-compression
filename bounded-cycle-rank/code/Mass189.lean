/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Escape189

/-!
# A genuine two-way alternative for the mass of small blocks
-/

@[expose] public section

noncomputable section

namespace Cerny189.Follow

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny188.Charts Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j : ℕ} {p : List A}


open Cerny167 Cerny169

theorem lesser {a b r ρ E F : ℝ} (pa : 0 < a) (pb : 0 ≤ b) (pf : 0 ≤ F)
    (tot : a+b=r) (ratio : ρ*a=r) (bound : b ≤ ρ*E+F) :
    min a b ≤ 2*(E+F) := by
  have main : a*b ≤ r*(E+F) := calc
    _ ≤ a*(ρ*E+F) := mul_le_mul_of_nonneg_left bound pa.le
    _ = r*E+a*F := by rw [← ratio]; ring
    _ ≤ r*(E+F) := by
      rw [mul_add]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (by linarith only [pb,tot]) pf)
  have l : r*min a b ≤ 2*(a*b) := by
    rw [← tot,add_mul]
    have t := mul_le_mul_of_nonneg_left (min_le_left a b) pb
    have z := mul_le_mul_of_nonneg_left (min_le_right a b) pa.le
    linarith only [t,z]
  exact le_of_mul_le_mul_left (show r*min a b ≤ r*(2*(E+F)) by
    linarith only [l,main]) (by linarith only [pa,pb,tot])

omit [DecidableEq A] in
theorem either_mass [Nonempty Q] (sc : TransitiveAction δ) (frame : R = out δ p)
    (sub : X ⊆ R) {a : ℝ} (nn : 0 ≤ a)
    (keep : ∀ w : List A, w.length ≤ j*mixingCost (Fintype.card Q) →
      R.card ≤ (go δ R (w++p)).card + s)
    (inv : ∀ w : List A, w.length ≤ j*mixingCost (Fintype.card Q) →
      ((sources δ X (w++p) (R \ X)).card : ℝ) ≤ a) :
    min (X.card : ℝ) (R \ X).card ≤ 2*(a + (R.card/(4:ℝ)^j+s)) := by
  by_cases emp : X.card = 0
  · exact (min_le_left ..).trans (by rw [emp,Nat.cast_zero]; positivity)
  have px : 0 < (X.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero emp
  let ρ := (R.card : ℝ) / X.card
  have ratio : ρ * X.card = (R.card : ℝ) := div_mul_cancel₀ _ px.ne'
  obtain ⟨I,_,π,W,b⟩ := blend sc frame
    (show 0 ≤ ρ by unfold ρ; positivity) ratio.symm j
  let D := sources δ univ p (R \ X)
  have low (i : I) : ((R \ X).card : ℝ) ≤ (sources δ R (W i) D).card + (s : ℝ) := by
    have back : go δ R (W i++p) ⊆ R := by
      rw [go_append]
      exact (go_sub ..).trans frame.ge
    have l := lower_sources back (keep _ (b.cost i)) (show R \ X ⊆ R from sdiff_subset)
    unfold D
    rw [precomp]
    exact_mod_cast l
  have high (i : I) : ((sources δ X (W i) D).card : ℝ) ≤ a := by
    unfold D
    rw [precomp]
    exact inv _ (b.cost i)
  have p₁ := b.law.mono low
  have p₂ := b.law.mono high
  rw [b.law.constant,avg_add,b.law.constant] at p₁
  rw [b.law.constant] at p₂
  refine lesser px (Nat.cast_nonneg _) (by positivity) ?_ ratio ?_
  · exact_mod_cast (Nat.add_comm ..).trans (card_sdiff_add_card_eq_card sub)
  have up := mul_le_mul_of_nonneg_left p₂ b.pos
  linarith only [p₁,b.compare D,up]

end Cerny189.Follow
