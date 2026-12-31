/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Repeat202
public import Mathlib.Data.Nat.Find

/-!
# A word bound from two actual transformations

A set of disagreements may be selected before a path is known. Each label system is
only required to place its fibres in cycles of one of the two selected letters. Other
letters can be used freely by the word obtained below.
-/

@[expose] public section

namespace Cerny202.Wide

open Finset
open scoped Classical

variable {X A B C L : Type*}

/-- Words act in the given list order. -/
def run (F : L → X → X) (w : List L) (x : X) : X := w.foldl (fun t l ↦ F l t) x

@[simp] theorem run_nil (F : L → X → X) (x : X) : run F [] x = x := rfl

@[simp] theorem run_cons (F : L → X → X) (l : L) (w : List L) (x : X) :
    run F (l :: w) x = run F w (F l x) := rfl

theorem run_append (F : L → X → X) (v w : List L) (x : X) :
    run F (v ++ w) x = run F w (run F v x) := by simp [run]

/-- A cost with minimum-length witnesses. -/
def Exact (F : L → X → X) (t : X) (d : X → ℕ) : Prop :=
  ∀ x, (∃ w : List L, w.length = d x ∧ run F w x = t) ∧
    ∀ w : List L, run F w x = t → d x ≤ w.length

theorem exists_exact (F : L → X → X) (t : X)
    (h : ∀ x, ∃ w : List L, run F w x = t) : ∃ d : X → ℕ, Exact F t d := by
  have ex (x : X) : ∃ k : ℕ, ∃ w : List L, w.length = k ∧ run F w x = t := by
    obtain ⟨w, hw⟩ := h x
    exact ⟨_, w, rfl, hw⟩
  exact ⟨fun x ↦ Nat.find (ex x), fun x ↦
    ⟨Nat.find_spec (ex x), fun w hw ↦ Nat.find_min' (ex x) ⟨w, rfl, hw⟩⟩⟩

variable {F : L → X → X} {t : X} {d : X → ℕ}

theorem Exact.step (e : Exact F t d) (l : L) (x : X) : d x ≤ d (F l x) + 1 := by
  obtain ⟨w, hw, ht⟩ := (e (F l x)).1
  simpa only [List.length_cons, hw] using (e x).2 (l :: w) ht

theorem Exact.earlier (e : Exact F t d) {x : X} (pos : 0 < d x) :
    ∃ y, d y + 1 = d x := by
  obtain ⟨w, hw, ht⟩ := (e x).1
  cases w with
  | nil => simp at hw; omega
  | cons l w =>
    have h := (e (F l x)).2 w ht
    have k := e.step l x
    rw [List.length_cons] at hw
    exact ⟨F l x, by omega⟩

theorem Exact.level (e : Exact F t d) (x : X) (k : ℕ) (h : k ≤ d x) :
    ∃ y, d y = d x - k := by
  induction k with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := e.earlier (x := y) (by omega)
    exact ⟨v, by omega⟩

/-- Mutual reachability under powers suffices. The two letters may be singular elsewhere. -/
def Tours (D : Finset X) (f : X → X) (a : X → A) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, a y = a x → ∃ k : ℕ, f^[k] x = y

theorem Tours.chains {D : Finset X} {f : X → X} {a : X → A} (h : Tours D f a)
    (r : X → ℕ) : Chains D r f a := fun x hx y hy eq _ ↦ h x hx y hy eq

theorem word_bill [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (F : L → X → X) (t : X) (h : ∀ x, ∃ w : List L, run F w x = t)
    (i j : L) (D : Finset X) (a : X → A) (b : X → B) (c : X → C)
    (ca : Tours D (F i) a) (cb : Tours D (F j) b)
    (ac : ∀ x ∈ D, ∀ y ∈ D, a x = a y → c x = c y)
    (bc : ∀ x ∈ D, ∀ y ∈ D, b x = b y → c x = c y)
    (distinct : ∀ x ∈ D, F i x ≠ F j x) (x : X) :
    ∃ w : List L, run F w x = t ∧
      3 * (w.length + 1) + D.card + (D.image c).card ≤
        3 * Fintype.card X + (D.image a).card + (D.image b).card := by
  obtain ⟨d, e⟩ := exists_exact F t h
  let r (y : X) := d x - d y
  have step (l : L) (y : X) : r (F l y) ≤ r y + 1 := by
    have h1 := e.step l y
    unfold r
    omega
  have levels : range (d x + 1) ⊆ univ.image r := by
    intro n hn
    have hl := mem_range.mp hn
    obtain ⟨y, hy⟩ := e.level x n (by omega)
    exact mem_image.mpr ⟨y, mem_univ _, by unfold r; omega⟩
  have lower := card_le_card levels
  rw [card_range] at lower
  have upper : (univ.image r).card ≤ Fintype.card X := by
    rw [← card_univ]
    exact card_image_le
  have price := repeated_disagreement D r (F i) (F j) a b c (step i) (step j)
    (ca.chains r) (cb.chains r) ac bc distinct
  obtain ⟨w, hw, ht⟩ := (e x).1
  exact ⟨w, ht, by omega⟩

#print axioms word_bill

end Cerny202.Wide
