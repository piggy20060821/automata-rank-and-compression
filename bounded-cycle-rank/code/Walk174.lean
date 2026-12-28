/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cover173

/-!
# Short walks on a symmetric relation
-/

@[expose] public section

noncomputable section

namespace Cerny174

open Finset
open scoped Classical
universe u
variable {V : Type u} {R : V → V → Prop} {x y z : V} {a b i j h n m d : ℕ} {P S T U : Finset V}

/-- A walk of exactly the given length. -/
def Walk (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | i+1, x, y => ∃ z, R x z ∧ Walk R i z y

/-- Excludes odd closed walks, including loops, through length 2h+1. -/
def Girth (R : V → V → Prop) (h : ℕ) : Prop :=
  ∀ ⦃x : V⦄ ⦃d : ℕ⦄, d ≤ 2*h+1 → d%2=1 → ¬ Walk R d x x

end Cerny174
