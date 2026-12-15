/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# An eight-state binary circular automaton with word ranks exactly one, three and eight
-/

@[expose] public section

noncomputable section

namespace Cerny103

namespace Eight

open Finset

abbrev Q := Fin 8

def cycle (x : Q) := x + 1

/-- The table in state order is [0, 0, 1, 0, 3, 3, 1, 3]. -/
def fold (x : Q) : Q :=
  if x = 0 ∨ x = 1 ∨ x = 3 then 0 else if x = 2 ∨ x = 6 then 1 else 3

/-- False is the cycle and true is the singular letter. -/
def letter (c : Bool) (x : Q) : Q :=
  if c then fold x else cycle x

def run (w : List Bool) (x : Q) : Q :=
  w.foldl (fun s c ↦ letter c s) x

def states (w : List Bool) : Finset Q := univ.image (run w)

def rank (w : List Bool) := (states w).card

def triple (i : Q) : Finset Q := {i, 1+i, 3+i}

theorem triple_card : ∀ i, (triple i).card = 3 := by decide

theorem fold_triple : ∀ i, ((triple i).image fold).card = 1 ∨
    (triple i).image fold = triple 0 := by decide

theorem cycle_triple : ∀ i, (triple i).image cycle = triple (i+1) := by decide

theorem cycle_univ : (univ : Finset Q).image cycle = univ := by decide
theorem fold_univ : (univ : Finset Q).image fold = triple 0 := by decide

theorem states_step (w : List Bool) (c : Bool) :
    states (w ++ [c]) = (states w).image (letter c) := by
  unfold states run
  simp [image_image, Function.comp_def]

theorem all_images (w : List Bool) :
    (states w).card = 1 ∨ states w = univ ∨ ∃ i, states w = triple i := by
  induction w using List.reverseRecOn with
  | nil =>
      right
      left
      change (univ : Finset Q).image id = univ
      exact image_id
  | append_singleton w c ih =>
      rw [states_step]
      rcases ih with h | h | ⟨i, h⟩
      · obtain ⟨x, hx⟩ := card_eq_one.mp h
        left
        simp [hx]
      · rw [h]
        cases c
        · exact Or.inr (Or.inl cycle_univ)
        · exact Or.inr (Or.inr ⟨0, fold_univ⟩)
      · rw [h]
        cases c
        · exact Or.inr (Or.inr ⟨i+1, cycle_triple i⟩)
        · exact (fold_triple i).imp_right fun h' ↦ Or.inr ⟨0, h'⟩

theorem word_ranks (w : List Bool) :
    rank w = 1 ∨ rank w = 3 ∨ rank w = 8 := by
  unfold rank
  rcases all_images w with h | h | ⟨i, h⟩
  · exact Or.inl h
  · rw [h]
    exact Or.inr (Or.inr (by decide))
  · rw [h]
    exact Or.inr (Or.inl (triple_card i))

theorem reset : rank [true, true] = 1 := by decide

theorem ranks_of_generators : rank [true] = 3 ∧ rank [false] = 8 := by decide

theorem no_rank_two (w : List Bool) : rank w ≠ 2 := by
  rcases word_ranks w with h | h | h <;> rw [h] <;> decide

#print axioms reset
#print axioms word_ranks
#print axioms no_rank_two

end Eight

end Cerny103
