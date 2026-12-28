/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import TestSchedule
public import Mathlib.Data.Fintype.Vector

/-!
# Elementary integration over a finite independent random set
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

variable {V : Type*} [DecidableEq V] {p : ℝ}

def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark_nn (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num

def event (p : ℝ) : List V → (Finset V → ℝ) → Finset V → ℝ
  | [], f, X => f X
  | x::xs, f, X => p * event p xs f (insert x X) + (1-p) * event p xs f X

variable (xs : List V) (X : Finset V)

theorem event_const (p a : ℝ) : event p xs (fun _ ↦ a) X = a := by
  induction xs generalizing X with
  | nil => rfl
  | cons x xs ih => rw [event,ih,ih]; ring

theorem event_add (p : ℝ) (f g : Finset V → ℝ) :
    event p xs (fun A ↦ f A + g A) X = event p xs f X + event p xs g X := by
  induction xs generalizing X with
  | nil => rfl
  | cons x xs ih => rw [event,event,event,ih,ih]; ring

theorem event_sub (p : ℝ) (f g : Finset V → ℝ) :
    event p xs (fun A ↦ f A - g A) X = event p xs f X - event p xs g X := by
  induction xs generalizing X with
  | nil => rfl
  | cons x xs ih => rw [event,event,event,ih,ih]; ring

theorem event_scale (p a : ℝ) (f : Finset V → ℝ) :
    event p xs (fun A ↦ a * f A) X = a * event p xs f X := by
  induction xs generalizing X with
  | nil => rfl
  | cons x xs ih => rw [event,event,ih,ih]; ring

theorem event_sum {I : Type*} (p : ℝ) (s : Finset I) (f : I → Finset V → ℝ) :
    event p xs (fun A ↦ ∑ i ∈ s, f i A) X = ∑ i ∈ s, event p xs (f i) X := by
  induction xs generalizing X with
  | nil => rfl
  | cons x xs ih =>
    simp only [event,ih,mul_sum,sum_add_distrib]

structure Coin (p : ℝ) : Prop where
  nn : 0 ≤ p
  up : p ≤ 1

theorem event_le (hp : Coin p) {f g : Finset V → ℝ} (le : ∀ A, f A ≤ g A) :
    event p xs f X ≤ event p xs g X := by
  induction xs generalizing X with
  | nil => exact le _
  | cons x xs ih =>
    rw [event,event]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) hp.nn)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hp.up))

def Local (S : Finset V) (f : Finset V → ℝ) :=
  ∀ x ∉ S, ∀ A, f (insert x A) = f A

theorem Local.stays {S : Finset V} {f : Finset V → ℝ} (u : Local S f) (p : ℝ) :
    Local S (event p xs f) := by
  intro x hx A
  induction xs generalizing A with
  | nil => exact u x hx A
  | cons b bs ih =>
    rw [event,event,insert_comm,ih,ih]

theorem independent (p : ℝ) {S T : Finset V} {f g : Finset V → ℝ}
    (df : Local S f) (dg : Local T g) (dis : Disjoint S T) :
    event p xs (fun A ↦ f A * g A) X = event p xs f X * event p xs g X := by
  induction xs generalizing X with
  | nil => rfl
  | cons b bs ih =>
    rw [event,event,event,ih,ih]
    by_cases a : b ∈ S
    · rw [dg.stays bs p b (disjoint_left.mp dis a)]
      ring
    rw [df.stays bs p b a]
    ring

variable [Fintype V]

def average (p : ℝ) (f : Finset V → ℝ) : ℝ :=
  event p univ.toList f ∅

theorem count_present (p : ℝ) (x : V) : average p (fun A ↦ mark (x ∈ A)) = p := by
  suffices aux : ∀ (l : List V) (D : Finset V), l.Nodup →
      event p l (fun A ↦ mark (x ∈ A)) D =
      (if x ∈ D then 1 else if x ∈ l then p else 0) by
    simpa [average] using aux univ.toList ∅ (nodup_toList _)
  intro l D
  induction l generalizing D with
  | nil => simp [event,mark]
  | cons y ys ih =>
    intro nd
    obtain ⟨no,ok⟩ := List.nodup_cons.mp nd
    rw [event,ih _ ok,ih _ ok]
    by_cases eq : x = y
    · subst y
      by_cases a : x ∈ D <;> simp [a,no]
    by_cases a : x ∈ D <;> by_cases b : x ∈ ys <;> simp [eq,a,b]
    ring

end Binary
end Cerny195
