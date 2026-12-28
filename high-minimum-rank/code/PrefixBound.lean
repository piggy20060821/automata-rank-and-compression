/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import ThirdSquare175

/-!
# A rank decrease after any prescribed prefix
This statement has no shortest-word premise and makes no assumption on the alphabet size.
-/
@[expose] public section
noncomputable section

namespace Cerny175

open Finset Cerny104 Cerny105 Cerny105.Rows Cerny110
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C : Finset Q} {p z : List A} {b : ℕ} {f : Q → ℚ}

theorem reader_prefix (sc : TransitiveAction δ) (e : ExactOne (family δ z) C)
    (h : Reads δ C b f) (nonmin : (out δ z).card < (out δ p).card) :
    ∃ u : List A, u.length ≤ 2 * (Fintype.card Q - (out δ p).card) + max b 1 ∧
      (out δ (p ++ u)).card < (out δ p).card :=
  first_exit (closed δ z) e h (escapes sc e h nonmin)

/-- One short preparatory word suffices for every prefix. -/
theorem thin_prefix (sc : TransitiveAction δ) (least : Least δ z)
    {v : List A} (thin : (out δ v).card < 3 * (out δ z).card)
    (nonmin : (out δ z).card < (out δ p).card) :
    ∃ u : List A, u.length ≤ 2 * (Fintype.card Q - (out δ p).card) + max v.length 1 ∧
      (out δ (p ++ u)).card < (out δ p).card := by
  obtain ⟨_, transv, _, reader⟩ := pull_test least thin
  exact reader_prefix sc transv reader nonmin

/-- The local assertion of Theorem 1, including the boundary n = 3r. -/
theorem third_prefix (sc : TransitiveAction δ) (least : Least δ z)
    (high : Fintype.card Q ≤ 3 * (out δ z).card)
    (nonmin : (out δ z).card < (out δ p).card) :
    ∃ u : List A, u.length ≤ 2 * (Fintype.card Q - (out δ p).card) + 1 ∧
      (out δ (p ++ u)).card < (out δ p).card := by
  obtain ⟨a, drop⟩ := letter_drop (nonmin.trans_le (card_le_univ _))
  simpa using thin_prefix sc least (drop.trans_le high) nonmin

end Cerny175
