/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Route203

/-!
# Forcing a common price and changing the actual route

The two initial loss paths need no common choice of alphabet letters. A new suffix
may be selected after the replacement, charging its actual cost.
-/

@[expose] public section

namespace Cerny203.Wide

open Finset

variable {X Q A : Type*}

/-- Two descending routes avoid each other only by using extra vertices of equal price. -/
theorem meet_price [DecidableEq X] (E : Finset X) (d : X → ℕ)
    (a p : ℕ → X) (k h D : ℕ)
    (long : k + (E.card - D) ≤ h)
    (left : ∀ i, k ≤ i → i ≤ h → a i ∈ E ∧ d (a i) = i)
    (right : ∀ i, 0 < i → i ≤ D → p i ∈ E ∧ d (p i) = i) :
    ∃ i, k ≤ i ∧ i ≤ h ∧ a i = p i := by
  by_contra! miss
  have ai : Set.InjOn a ↑(Icc k h) := by
    intro i hi j hj eq
    obtain ⟨li, ri⟩ := mem_Icc.mp hi
    obtain ⟨lj, rj⟩ := mem_Icc.mp hj
    exact (left i li ri).2.symm.trans ((congrArg d eq).trans (left j lj rj).2)
  have pi : Set.InjOn p ↑(Icc 1 D) := by
    intro i hi j hj eq
    obtain ⟨li, ri⟩ := mem_Icc.mp hi
    obtain ⟨lj, rj⟩ := mem_Icc.mp hj
    exact (right i li ri).2.symm.trans ((congrArg d eq).trans (right j lj rj).2)
  have dis : Disjoint ((Icc k h).image a) ((Icc 1 D).image p) := by
    apply disjoint_left.mpr
    intro x ha hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, eq⟩ := mem_image.mp hp
    obtain ⟨li, ri⟩ := mem_Icc.mp hi
    obtain ⟨lj, rj⟩ := mem_Icc.mp hj
    have same := (right j lj rj).2.symm.trans ((congrArg d eq).trans (left i li ri).2)
    subst j
    exact miss i li ri eq.symm
  have each : (Icc k h).image a ∪ (Icc 1 D).image p ⊆ E := by
    intro x hx
    rcases mem_union.mp hx with ha | hp
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      exact (left i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).1
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact (right i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).1
  have count := card_le_card each
  rw [card_union_of_disjoint dis, card_image_of_injOn ai, card_image_of_injOn pi,
    Nat.card_Icc, Nat.card_Icc] at count
  omega

variable [DecidableEq Q] {F : A → Q → Q} {E : Finset (Finset Q)}
  {d : Finset Q → ℕ} {S P : Finset Q} {v w : List A} {k : ℕ}

/-- Reach the prescribed pair exactly k steps before the initial support's loss time.
The returned support also admits a physical loss path of length exactly k. -/
theorem Prices.splice (net : Prices F E d) (first : Short F S v) (two : P.card = 2)
    (path : Short F P w) (pos : 0 < k) (le : v.length ≤ w.length)
    (long : k + (E.card - w.length) ≤ v.length) :
    ∃ u : List A, u.length + k = v.length ∧ (move F S u).card = S.card ∧
      slot F P w k ⊆ move F S u ∧ Short F (move F S u) (w.drop (w.length - k)) := by
  obtain ⟨e, he, sub, onPair⟩ := first.mark
  obtain ⟨i, lo, hi, same⟩ := meet_price E d (slot F e v) (slot F P w)
    k v.length w.length long
    (fun j l r ↦ net.slot_price he onPair (pos.trans_le l) r)
    (fun j l r ↦ net.slot_price two path l r)
  obtain ⟨t, tl, tt⟩ := slot_trace F P w lo (hi.trans le)
  let u := v.take (v.length - i) ++ t
  have cost : u.length + k = v.length := by
    simp only [u, List.length_append, List.length_take, tl]
    omega
  have contains : slot F P w k ⊆ move F S u := by
    dsimp only [u]
    rw [← tt, ← same, move_append]
    exact image_mono _ (image_mono _ sub)
  have size := first.before (show u.length < v.length by omega)
  refine ⟨u, cost, size, contains, loss_of_subset contains (path.suffix pos).loss, ?_⟩
  intro z hz
  rw [size, ← move_append] at hz
  have bound := first.least _ hz
  rw [List.length_append] at bound
  rw [List.length_drop]
  omega

/-- Actual-word transfer. The target can express a minimum rank or another accepted
family. All support-specific decisions are allowed at the middle of the new word. -/
theorem Prices.bill (net : Prices F E d) (first : Short F S v) (two : P.card = 2)
    (path : Short F P w) (pos : 0 < k) (longest : ∀ e ∈ E, d e ≤ w.length)
    (goal : Finset Q → Prop) (H U q : ℕ) (bound : v.length ≤ H)
    (after : ∃ z : List A, z.length ≤ U ∧ goal (move F (move F S v) z))
    (test : ∀ u : List A, u.length + k = v.length → (move F S u).card = S.card →
      slot F P w k ⊆ move F S u → Short F (move F S u) (w.drop (w.length - k)) →
      ∃ z : List A, z.length ≤ k + q ∧ goal (move F (move F S u) z)) :
    ∃ z : List A, z.length ≤ max (U + (E.card - w.length) + k - 1) (H + q) ∧
      goal (move F S z) := by
  by_cases long : k + (E.card - w.length) ≤ v.length
  · obtain ⟨e, he, _, onPair⟩ := first.mark
    obtain ⟨mem, eq⟩ := net.actual e he v onPair
    have le := eq.symm.trans_le (longest e mem)
    obtain ⟨u, len, size, sub, short⟩ := net.splice first two path pos le long
    obtain ⟨z, cz, hz⟩ := test u len size sub short
    exact ⟨u ++ z, by rw [List.length_append]; omega, by rw [move_append]; exact hz⟩
  · obtain ⟨z, cz, hz⟩ := after
    exact ⟨v ++ z, by rw [List.length_append]; omega, by rw [move_append]; exact hz⟩

#print axioms meet_price
#print axioms Prices.splice
#print axioms Prices.bill

end Cerny203.Wide
