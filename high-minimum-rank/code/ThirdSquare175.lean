/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ThreeTimes175

/-!
# All defect squares for strongly connected actions of minimum rank at least one third
-/

@[expose] public section

noncomputable section

namespace Cerny175

open Finset Module Cerny104 Cerny105 Cerny105.Rows Cerny110
open scoped Classical
universe u
variable {Q : Type u} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P S T U V I J C D : Finset Q} {p q w v z : List A} {x y : Q}
    {i j k b d m n r t : ℕ} {F : Set (Finset Q)} {f g : Q → ℚ}

/-- A nontrivial transformation action cannot consist entirely of permutations. -/
theorem letter_drop (low : (out δ z).card < Fintype.card Q) :
    ∃ a : A, (out δ [a]).card < Fintype.card Q := by
  by_contra! full
  have h (w : List A) : out δ w = univ := by
    induction w using List.reverseRecOn with
    | nil => simp [out]
    | append_singleton u a ih =>
      rw [out_append,ih]
      exact eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; exact full a)
  rw [h z,card_univ] at low
  exact (lt_irrefl _ low)

theorem one_letter (sc : TransitiveAction δ) (least : Least δ z)
    (a : A) (thin : (out δ [a]).card < 3 * (out δ z).card)
    (hk : k ≤ Fintype.card Q - (out δ z).card) :
    ∃ w : List A, k ≤ Fintype.card Q - (out δ w).card ∧ w.length ≤ k^2 := by
  simpa using three_times sc least thin hk

/-- Only the size of the true minimum rank and strong connectivity enter here. -/
theorem third_square (sc : TransitiveAction δ) (least : Least δ z)
    (high : Fintype.card Q ≤ 3 * (out δ z).card)
    (hk : k ≤ Fintype.card Q - (out δ z).card) :
    ∃ w : List A, k ≤ Fintype.card Q - (out δ w).card ∧ w.length ≤ k^2 := by
  by_cases kz : k = 0
  · exact ⟨[],by omega,by simp⟩
  obtain ⟨a,ha⟩ := letter_drop (show (out δ z).card < Fintype.card Q by omega)
  exact one_letter sc least a (ha.trans_le high) hk

/-- The true minimum is attained in the required square budget. -/
theorem third_min (sc : TransitiveAction δ) (least : Least δ z)
    (high : Fintype.card Q ≤ 3 * (out δ z).card) :
    ∃ w : List A, (out δ w).card = (out δ z).card ∧
      w.length ≤ (Fintype.card Q - (out δ z).card)^2 := by
  obtain ⟨w,drop,l⟩ := third_square sc least high le_rfl
  have m := least w
  have n := card_le_univ (out δ w)
  exact ⟨w,by omega,l⟩

#print axioms one_letter
#print axioms third_square
#print axioms third_min

end Cerny175
