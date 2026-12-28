/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PlateauRank192

/-!
# A finite family of starting rows closed under a random word
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Many

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A count divided by the number of starting points. -/
def freq (R : I → Finset Q) (F : Finset Q) (i : I) : ℝ :=
  ((R i ∩ F).card:ℝ) / (R i).card

/-- The same lottery over genuine words implements a transition on the
uniform rows. The sets need not be disjoint. -/
structure Protocol (δ : A → Q → Q) (q L : ℕ) (I J : Type*) [Fintype I] [Fintype J] where
  R : I → Finset Q
  count : Fintype.card I ≤ q
  live : ∀ i, (R i).Nonempty
  entry : List A
  entry_cost : entry.length ≤ L
  cover : ∀ x, ∃ i, run δ entry x ∈ R i
  tail : List A
  W : J → List A
  law : J → ℝ
  wpos : ∀ j, 0 < law j
  wsum : ∑ j, law j = 1
  cost : ∀ j, (W j).length ≤ L
  support : ∀ u : List A, u.length < Fintype.card Q →
    ∃ j, run δ (W j) = run δ (u ++ tail)
  T : I → I → ℝ
  total : ∀ i, ∑ j, T i j = 1
  floorT : ∀ i j, 1/(2*(q:ℝ)^2*Fintype.card Q) ≤ T i j
  transition : ∀ (F : Finset Q) i,
    ∑ j, law j * freq R (pre δ (W j) F) i = ∑ k, T i k * freq R F k

end Many

end Cerny192
