/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkPaths179

/-!
# A bounded list of input words prepared before the shared terminal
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

/-- When x is occupied, a list of at most Kn actions detects each disagreement
between a true terminal and the target. The list can depend on the history law
but is fixed before choosing the terminal and the disappearing output. -/
def Attack (δ : A → Q → Q) (z : List A) (L d K : ℕ) : Prop :=
  ∀ (P : Finset Q) (μ : Law A), Prob μ → ∀ x : Q, 0 < held δ P μ x →
    ∃ W : Finset (List A), W.card ≤ K*Fintype.card Q ∧ (∀ a ∈ W, a.length ≤ L) ∧
      ∀ (v : List A) (y : Q), y ∈ out δ v → y ∉ out δ (z++v) →
        ∃ a ∈ W, held δ P μ x ≤ (d:ℝ)*K*misses δ P (post μ a) v y

#print axioms Attack

end Cerny180.Thin
