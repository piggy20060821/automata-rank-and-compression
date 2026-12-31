/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ProbeCost180

/-!
# A local linear test for every marked history suffices
-/

@[expose] public section

noncomputable section

namespace Cerny180.Thin

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open Cerny179.Mark
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x b r g₀ a κ s B D E M V γ ε τ ρ : ℝ} {j n l m H k d K L : ℕ}

open Cerny177.Waves

variable {J : Type*} [Fintype J] {μ : Law A} {y i : Q}

/-- A local physical witness. Its first mark and its dimension may depend on the query.
Once selected, the row and its operations have to work for all future queries. -/
def Shows (δ : A → Q → Q) (P : Finset Q) (Z : List A → J → ℝ) (u : List A)
    (L K : ℕ) (v : List A) (y : Q) : Prop :=
  ∃ (r : Q → ℝ) (W : Finset (List A)),
    atCut δ v y ⬝ᵥ r ≠ 0 ∧ W.card ≤ K ∧ (∀ a ∈ W, a.length ≤ L) ∧
    ∀ (s : List A) (z : Q), atCut δ s z ⬝ᵥ r ≠ 0 →
      ∃ D, Z u ⬝ᵥ D ≠ 0 ∧ ∀ w : List A, Z w ⬝ᵥ D ≠ 0 →
        ∃ a ∈ W, act δ (w++a++s) (ones P) z ≠ 1

/-- The local prefix, coordinates, and even the family of witnesses can be chosen
after seeing the terminal and label. The outer basis removes this dependence. -/
theorem supply (h : Prob μ) (pos : 0 < held δ P μ i) (Z : List A → J → ℝ)
    (dim : Fintype.card J ≤ m)
    (ready : ∀ u, i ∈ go δ P u → Shows δ P Z u L K v y) :
    ∃ r : Detector δ P μ i L (m+1) K, atCut δ v y ⬝ᵥ r.row ≠ 0 := by
  obtain ⟨u,mark,good⟩ := mark_pick δ P h i pos Z dim
  obtain ⟨r,W,live,cap,lim,cost⟩ := ready u mark
  refine ⟨⟨r,W,cap,lim,?_⟩,live⟩
  intro s z picked
  obtain ⟨D,hit,real⟩ := cost s z picked
  exact local_price δ P h s z i cap (good D hit) ⟨u,hit⟩ real

#print axioms supply

end Cerny180.Thin
