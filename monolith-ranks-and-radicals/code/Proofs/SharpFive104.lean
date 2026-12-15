/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MinimumOrder104
public import OddWitness104

/-!
# Exact order five for a simple reducible action without a complex invariant line
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Augmentation

/-- The same notion of complex invariant line occurs on both sides.
The witness is binary, strongly connected, has generator ranks five and three,
and resets in two letters, none of which is itself constant. -/
theorem sharp_five :
    (∀ {Q A : Type*} [DecidableEq Q] [Fintype Q] [Nonempty Q] (δ : A → Q → Q),
      Simple δ → (¬ Irred ℂ δ) → NoLine ℂ δ → 5 ≤ Fintype.card Q) ∧
    (Fintype.card (OddTable.Q 2) = 5 ∧
      Simple (OddTable.δ 2) ∧
      (∀ x y, ∃ w, run (OddTable.δ 2) w x = y) ∧
      rk (OddTable.δ 2) [false] = 5 ∧ rk (OddTable.δ 2) [true] = 3 ∧
      (∀ x y, run (OddTable.δ 2) [true,true] x = run (OddTable.δ 2) [true,true] y) ∧
      (¬ Irred ℂ (OddTable.δ 2)) ∧ NoLine ℂ (OddTable.δ 2)) :=
  ⟨fun _δ s r l ↦ min_order s l r,OddTable.five⟩

#print axioms sharp_five

end Cerny104

