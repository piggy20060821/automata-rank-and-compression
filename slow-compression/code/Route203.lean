/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WordBill202
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Descending prices along a physical first loss

A support and a tracked pair use exactly the same letters. No transitivity is assumed.
-/

@[expose] public section

namespace Cerny203.Wide

open Finset
open Cerny202.Wide

variable {Q A : Type*} [DecidableEq Q]

/-- Physical image of a finite support under an ordinary input word. -/
def move (F : A → Q → Q) (S : Finset Q) (v : List A) : Finset Q :=
  S.image (run F v)

variable {F : A → Q → Q} {S T : Finset Q} {v w : List A} {h j k : ℕ}

@[simp] theorem move_nil (F : A → Q → Q) (S : Finset Q) : move F S [] = S := by
  simp [move, show run F [] = id from rfl]

theorem move_append (F : A → Q → Q) (S : Finset Q) (v w : List A) :
    move F S (v ++ w) = move F (move F S v) w := by
  simp only [move, image_image]
  congr 1
  funext x
  exact run_append F v w x

theorem size_le (F : A → Q → Q) (S : Finset Q) (v : List A) :
    (move F S v).card ≤ S.card := card_image_le

theorem loss_of_subset (sub : T ⊆ S) (loss : (move F T w).card < T.card) :
    (move F S w).card < S.card := by
  by_contra! hb
  have eq := (size_le F S w).antisymm hb
  have inj := card_image_iff.mp eq
  exact loss.ne (card_image_of_injOn (inj.mono sub))

/-- The actual word w causes a first loss as early as possible. -/
structure Short (F : A → Q → Q) (S : Finset Q) (w : List A) : Prop where
  loss : (move F S w).card < S.card
  least : ∀ v : List A, (move F S v).card < S.card → w.length ≤ v.length

theorem Short.pos (a : Short F S w) : 0 < w.length := by
  cases w with
  | nil => simpa using a.loss
  | cons => simp

theorem Short.before (a : Short F S w) (hv : v.length < w.length) :
    (move F S v).card = S.card :=
  (size_le F S v).antisymm (le_of_not_gt (fun bad ↦ hv.not_ge (a.least v bad)))

/-- A smaller support following the same word, if it also loses a point, is optimal too. -/
theorem Short.restrict (a : Short F S w) (sub : T ⊆ S)
    (loss : (move F T w).card < T.card) : Short F T w :=
  ⟨loss, fun u d ↦ a.least u (loss_of_subset sub d)⟩

theorem Short.mark (a : Short F S w) :
    ∃ e : Finset Q, e.card = 2 ∧ e ⊆ S ∧ Short F e w := by
  by_contra! bad
  apply a.loss.ne
  apply card_image_of_injOn
  intro x hx y hy eq
  by_contra hxy
  have cs : ({x, y} : Finset Q) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have loss : (move F {x, y} w).card < ({x, y} : Finset Q).card := by
    rw [card_pair hxy]
    simp [move, eq]
  exact bad {x, y} (card_pair hxy) cs (a.restrict cs loss)

/-- Support when there are j more letters of w left to read. -/
def slot (F : A → Q → Q) (S : Finset Q) (w : List A) (j : ℕ) : Finset Q :=
  move F S (w.take (w.length - j))

theorem slot_size (a : Short F S w) (pos : 0 < j) : (slot F S w j).card = S.card := by
  apply a.before
  rw [List.length_take]
  have := a.pos
  omega

theorem Short.suffix (a : Short F S w) (pos : 0 < j) :
    Short F (slot F S w j) (w.drop (w.length - j)) := by
  constructor
  · rw [slot_size a pos, slot, ← move_append, List.take_append_drop]
    exact a.loss
  · intro u hu
    rw [slot_size a pos, slot, ← move_append] at hu
    have bound := a.least _ hu
    rw [List.length_append, List.length_take] at bound
    rw [List.length_drop]
    omega

/-- The connecting word is literally a subword of w. -/
theorem slot_trace (F : A → Q → Q) (S : Finset Q) (w : List A) (lk : k ≤ j)
    (lj : j ≤ w.length) :
    ∃ u : List A, u.length = j - k ∧ move F (slot F S w j) u = slot F S w k := by
  refine ⟨(w.take (w.length - k)).drop (w.length - j), ?_, ?_⟩
  · rw [List.length_drop, List.length_take]
    omega
  · have cuts := List.take_append_drop (w.length - j) (w.take (w.length - k))
    rw [List.take_take, min_eq_left (by omega)] at cuts
    rw [slot, ← move_append, cuts]
    rfl

/-- Physical pair prices. Only supports admitting a merger need occur in E. -/
structure Prices (F : A → Q → Q) (E : Finset (Finset Q)) (d : Finset Q → ℕ) : Prop where
  actual : ∀ e : Finset Q, e.card = 2 → ∀ w, Short F e w → e ∈ E ∧ d e = w.length

theorem Prices.slot_price {E : Finset (Finset Q)} {d : Finset Q → ℕ} (p : Prices F E d)
    (two : S.card = 2) (a : Short F S w) (pos : 0 < j) (le : j ≤ w.length) :
    slot F S w j ∈ E ∧ d (slot F S w j) = j := by
  have eq := p.actual _ ((slot_size a pos).trans two) _ (a.suffix pos)
  rw [List.length_drop, show w.length - (w.length - j) = j by omega] at eq
  exact eq

end Cerny203.Wide
