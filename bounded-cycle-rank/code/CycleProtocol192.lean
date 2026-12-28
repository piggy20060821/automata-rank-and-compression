/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Paths192
public import SharedWord192

/-!
# Obtaining the abstract protocol from a word with at most q periodic orbits
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny191.Two Cerny192.Game

namespace Many

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    {δ : A → Q → Q} {a : List A} {b q : ℕ} {R : I → Finset Q}

variable [Fintype Q] [DecidableEq Q]

/-- A real implementation of the protocol, with the exact cost in the input alphabet. -/
def Front.protocol [Fintype I] [Fintype J] {P : Orbits δ a R} (D : Front P q J)
    (cost : a.length ≤ b) (few : Fintype.card I ≤ q) :
    Protocol δ q ((2 * b + 1) * Fintype.card Q) I (J × Spin R) where
  R := R
  count := few
  live := P.live
  entry := rep a (Fintype.card Q)
  entry_cost := by
    rw [rep_length, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  cover := P.cover
  tail := rep a (Fintype.card Q)
  W := D.word
  law := D.weight
  wpos := D.weight_pos
  wsum := D.weight_total
  cost := D.word_cost cost
  support := D.word_support
  T := D.kernel
  total := D.kernel_total
  floorT := D.kernel_floor
  transition := D.transition

/-- Physical cycles suffice, with index sets in the state universe even if the input
alphabet is infinite or belongs to a different universe. -/
theorem cycle_protocol [Nonempty Q] (sc : TransitiveAction δ) (cost : a.length ≤ b)
    (few : (circuits (run δ a)).card ≤ q) :
    ∃ (I J : Type uQ) (_ : Fintype I) (_ : Fintype J),
      Nonempty I ∧ Nonempty (Protocol δ q ((2 * b + 1) * Fintype.card Q) I J) := by
  obtain ⟨I, hi, R, ne, bound, P⟩ := orbit_family few
  obtain ⟨J, hj, ⟨D⟩⟩ := make_front P sc bound
  exact ⟨I, J × Spin R, hi, inferInstance, ne, ⟨D.protocol cost bound⟩⟩

#print axioms cycle_protocol

end Many

end Cerny192
