/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Row166
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Inverse queries in a table with one permutation per row
-/

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Pressure
open scoped Classical

variable {m V t k n : ℕ} [NeZero m]

/-- The table answers a query with the preimage of a gate position. -/
abbrev Plan (m V : ℕ) :=
  {σ : Equiv.Perm (Fin m) // ∀ z, (σ z).val / V = z.val / V}

instance (m V : ℕ) : Nonempty (Plan m V) := ⟨Equiv.refl _,fun _ ↦ rfl⟩

variable {σ τ : Plan m V} {l : List (Step m)} {x y z : Fin m}
    {s : Step m} {A B : Finset (Fin m)} {a b : List (Fin m)}

/-- A read is applied to a whole row. A separate test rejects an ambiguous row. -/
def useRow (V : ℕ) (u : Fin (20*m)) (z : Fin m) :=
  ∀ w : Fin m, w.val / V = z.val / V → Reads u w

def reply (σ : Plan m V) (u : Fin (20*m)) (z : Fin m) :=
  if useRow V u z then σ.val z else z

def walk (σ : Plan m V) (s : Step m) (x : Fin m) :=
  reply σ s.2 (x+s.1) - Fin.ofNat m s.2.val

def clean (V : ℕ) (s : Step m) (x : Fin m) := Clear V s.2 (x+s.1)

def asks (V : ℕ) (s : Step m) (x : Fin m) := useRow V s.2 (x+s.1)

def answers (σ : Plan m V) : List (Step m) → Fin m → Finset (Fin m)
  | [], _ => ∅
  | s::l, x =>
    let rest := answers σ l (walk σ s x)
    if asks V s x then insert (σ.val (x+s.1)) rest else rest

def intact (σ : Plan m V) : List (Step m) → Fin m → Prop
  | [], _ => True
  | s::l, x => clean V s x ∧ intact σ l (walk σ s x)

omit [NeZero m] in
theorem reply_row (σ : Plan m V) (u : Fin (20*m)) (z : Fin m) :
    (reply σ u z).val / V = z.val / V := by
  unfold reply
  split
  · exact σ.property z
  · rfl

omit [NeZero m] in
theorem reply_inj (σ : Plan m V) (u : Fin (20*m)) : Function.Injective (reply σ u) := by
  intro a b e
  have s : a.val / V = b.val / V := by rw [← reply_row σ u a,e,reply_row]
  have h : useRow V u a ↔ useRow V u b := by unfold useRow;rw [s]
  unfold reply at e
  rw [h] at e
  split at e
  · exact σ.val.injective e
  · exact e

theorem walk_inj (σ : Plan m V) (s : Step m) : Function.Injective (walk σ s) :=
  fun _ _ h ↦ add_right_cancel (reply_inj σ s.2 (sub_left_inj.mp h))

theorem real_step (σ : Plan m V) (q : clean V s x) :
    (asks V s x ↔ Reads s.2 (x+s.1)) ∧ walk σ s x = back σ.val s x := by
  have e : useRow V s.2 (x+s.1) ↔ Reads s.2 (x+s.1) :=
    ⟨fun h ↦ h _ rfl,fun h _ a ↦ (q _ a).mpr h⟩
  exact ⟨e,by by_cases r : Reads s.2 (x+s.1) <;> simp [walk,back,reply,query,e,r]⟩

theorem live (v : intact σ l x) (d : ∀ i ∈ answers σ l x, i ∉ A) :
    Survives V σ.val A l x := by
  induction l generalizing x with
  | nil => trivial
  | cons s l ih =>
    rw [intact] at v
    obtain ⟨q,b⟩ := real_step σ v.1
    rw [Survives,← b]
    refine ⟨v.1,fun h ↦ d _ ?_,ih v.2 (fun i m ↦ d i ?_)⟩
    · rw [answers,ite_eq_left (q.mpr h)]
      exact mem_insert_self ..
    · rw [answers]
      split
      · exact mem_insert_of_mem m
      · exact m

#print axioms live

end Cerny166
