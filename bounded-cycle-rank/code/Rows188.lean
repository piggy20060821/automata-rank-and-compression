/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Reserve188

/-!
# Loss on each actual sample and its complement at the same physical cost
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}

def allowance (P X : Finset Q) (p z : List A) (L B e : ℕ) (ρ γ ε : ℝ) : ℝ :=
  max 0 ((P.card : ℝ) - 2 * X.card) + e + ε +
    ρ * (γ * (L + (p.length : ℝ) + z.length)) + 2 * γ * (B + (z.length : ℝ))

omit [Fintype Q] in
theorem longer (δ : A → Q → Q) (U : Finset Q) (w z : List A) :
    lost δ w U ≤ lost δ (w++z) U := by
  unfold lost
  rw [go_append]
  exact sub_le_sub_left (Nat.cast_le.mpr (go_le ..)) _

omit [Fintype Q] in
theorem width (hard : Events.Hard δ X γ) (ng : 0 ≤ γ) (time : u.length ≤ B)
    (w z : List A) :
    (X.card : ℝ) - (go δ (go δ X u) (w++z)).card ≤
      γ * (B + (w.length : ℝ) + z.length) := by
  rw [← go_append]
  refine (hard _).trans (mul_le_mul_of_nonneg_left ?_ ng)
  simp only [List.length_append, Nat.cast_add]
  linarith only [(Nat.cast_le.mpr time : (u.length : ℝ) ≤ B)]

/-- The right side depends on a uniform length bound for the sampling words,
never on the probability of the specific sample used here. -/
theorem rows (b : Blend δ π W P X p ρ ε L)
    (keep : ∀ a : List A, a.length ≤ L → P.card ≤ (go δ P (a++p)).card + e)
    (hard : Events.Hard δ X γ) (ng : 0 ≤ γ) (bal : (P.card : ℝ) = ρ * X.card)
    (late : out δ z ⊆ X) (time : u.length ≤ B) (sub : go δ X u ⊆ P) (w : List A) :
    lost δ w (go δ X u) + lost δ w (P \ go δ X u) ≤
      allowance P X p z L B e ρ γ ε + ((ρ+2)*γ) * w.length := by
  have top : go δ P (w++z) ⊆ X := by
    rw [go_append]
    exact (go_sub ..).trans late
  have sub' : go δ (P \ go δ X u) (w++z) ⊆ X := (go_mono δ sdiff_subset _).trans top
  have d := delivery b keep hard ng bal sub' (w++z)
  have a := reserve sub top d
  have h : ((go δ X u).card : ℝ) ≤ X.card := Nat.cast_le.mpr (go_le ..)
  have q := width hard ng time w z
  refine (add_le_add (longer δ _ w z) (longer δ _ w z)).trans ?_
  simp only [List.length_append, Nat.cast_add] at a
  unfold allowance
  unfold lost at a ⊢
  linarith only [a,h,q]

#print axioms rows

end Cerny188.Charts
