/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Calibrate180
public import AttackPrice180

/-!
# Chaining the true image, the bounded list of inputs and the short-price obstruction
-/

@[expose] public section

noncomputable section

namespace Cerny180

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}
open Cerny177.Waves Cerny177.Short
namespace Bridge
variable {i j k l h m H J K L N D₀ : ℕ} {R r : List A}

open Cerny180.Thin

/-- This is a finite implication about one automaton and one true image.
Both the word length and the choice of image are quantified. -/
def Link (δ : A → Q → Q) (z : List A) (k : ℕ) :=
  ∀ (R : List A) (h : ℕ), (∀ b ∈ z, ∀ r : List A, r.length ≤ Fintype.card Q →
    ((out δ (R++r)).filter fun x ↦ x ∉ Function.periodicPts (δ b)).card ≤ h) →
      Attack δ z (R.length+(2*k+3)*Fintype.card Q) (h+1) (2^(k+1)+1)

/-- The class can be specified at arbitrary universe levels. -/
theorem link_uniform (k : ℕ) {C : ClassTest.{uQ,uA}}
    (bounded : ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (δ : A → Q → Q) (z : List A), C Q A δ z → TransitiveAction δ →
      Bounded δ z k ∧ Link δ z k) : Uniform C := by
  apply uniform_short
  intro l m lp mp
  obtain ⟨J,ok⟩ := tuning.{uQ,uA} l m k lp mp
  refine ⟨J,?_⟩
  intro Q A i d ne δ z p hc sc _ big guard cheap gap
  obtain ⟨cond,link⟩ := bounded δ z hc sc
  obtain ⟨R,h,hs,time,fee⟩ := ok δ z p cond big cheap
  have gp : 0 < (m:ℝ)/(Fintype.card Q:ℝ)^2 := by
    have := Fintype.card_pos (α:=Q)
    positivity
  exact exclude lp (Nat.succ_pos _) (Nat.succ_pos _) Fintype.card_pos gp guard gap
    time fee (link R h hs)

#print axioms link_uniform

end Bridge

end Cerny180
