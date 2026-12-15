/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Dyadic117

/-!
# Each directed incidence can be lost only when its two ends separate
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}

/-- Set of neighbors on the same side of S as x. -/
def same (M : Q → Finset Q) (S : Finset Q) (x : Q) :=
  (M x).filter fun y ↦ x ∈ S ↔ y ∈ S

def mono (M : Q → Finset Q) (S Y : Finset Q) :=
  ∑ x ∈ Y, (same M S x).card

/-- Only neighbors in the current region U across the fixed cut F
are still available. -/
def spent (M : Q → Finset Q) (F U : Finset Q) (x : Q) :=
  (M x).filter fun y ↦ y ∉ U ∨ (x ∈ F ↔ y ∈ F)

def account (M : Q → Finset Q) (F U T : Finset Q) :=
  ∑ x ∈ T, (spent M F U x).card

def side (F S : Finset Q) (x : Q) := (x ∈ F ↔ x ∈ S)

instance (F S : Finset Q) : DecidablePred (side F S) :=
  fun x ↦ inferInstanceAs (Decidable (x ∈ F ↔ x ∈ S))

def part (U F S : Finset Q) (x : Q) :=
  U.filter fun y ↦ (side F S y ↔ side F S x)

variable {M M' : Q → Finset Q}

theorem account_le (lt : ∀ x, M x ⊆ M' x) (F U T : Finset Q) :
    account M F U T ≤ account M' F U T := by
  apply sum_le_sum
  intro x _
  exact card_le_card (filter_subset_filter _ (lt _))

theorem account_erase (m : x ∈ T) (M : Q → Finset Q) (F U : Finset Q) :
    account M F U (T.erase x) + (spent M F U x).card = account M F U T :=
  sum_erase_add _ _ m

theorem account_start (inc : ∀ x ∈ Y, M x ⊆ Y) (F : Finset Q) :
    account M F Y Y ≤ mono M F Y := by
  apply sum_le_sum
  intro x mx
  apply card_le_card
  intro y my
  obtain ⟨a,b⟩ := mem_filter.mp my
  exact mem_filter.mpr ⟨a,b.resolve_left (not_not.mpr (inc x mx a))⟩

theorem account_one (M : Q → Finset Q) (F S U : Finset Q) (x : Q) :
    (spent M F (part U F S x) x).card ≤ (spent M F U x).card + (same M S x).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro y my
  obtain ⟨a,b⟩ := mem_filter.mp my
  by_cases d : y ∉ U ∨ (x ∈ F ↔ y ∈ F)
  · exact mem_union_left _ (mem_filter.mpr ⟨a,d⟩)
  apply mem_union_right
  refine mem_filter.mpr ⟨a,?_⟩
  have l : y ∈ U := by tauto
  have r : ¬(x ∈ F ↔ y ∈ F) := by tauto
  have n := b.resolve_right r
  have cc : ¬(side F S y ↔ side F S x) := fun p ↦ n (mem_filter.mpr ⟨l,p⟩)
  unfold side at cc
  tauto

theorem account_split (M : Q → Finset Q) (sub : T ⊆ Y) (F U S : Finset Q) :
    account M F (U.filter (side F S)) (T.filter (side F S)) +
      account M F (U.filter (fun x ↦ ¬side F S x)) (T.filter (fun x ↦ ¬side F S x)) ≤
        account M F U T + mono M S Y := by
  have b : mono M S T ≤ mono M S Y :=
    sum_le_sum_of_subset sub
  apply le_trans _ (Nat.add_le_add_left b _)
  unfold account mono
  rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have t := account_one M F S U x
  unfold part at t
  by_cases h : side F S x <;> simpa [h] using t

end Cerny117
