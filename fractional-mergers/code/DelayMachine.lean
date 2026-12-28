/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Selector

/-!
# A binary machine with a delayed test and an exit path
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

/-- Main positions and counter levels, together with a chain of helpers. -/
abbrev Space (V : Type*) (L B : ℕ) := (V × Fin L) ⊕ Fin B

variable {V : Type*} [DecidableEq V] {d L B : ℕ}
  [NeZero L] [NeZero B] (m : Selector V d) (A : Finset V) (o : V)

def due (i : Fin L) (b : Bool) : Prop := b = false ∧ i.val+1 = L

def level (i : Fin L) (b : Bool) : Fin L :=
  if b then 0 else if h : i.val+1 < L then ⟨i.val+1,h⟩ else 0

def main (x : V) (i : Fin L) : Space V L B := .inl (x,i)
def help (j : Fin B) : Space V L B := .inr j

def machine (b : Bool) : Space V L B → Space V L B
  | .inl (x,i) =>
    if due i b ∧ m.move b x ∈ A then help 0 else main (m.move b x) (level i b)
  | .inr j =>
    if b then
      if h : j.val + 1 < B then help ⟨j.val+1,h⟩ else main o 0
    else help 0

theorem main_step (b : Bool) (x : V) (i : Fin L) :
    machine (B:=B) m A o b (main x i) =
      if due i b ∧ m.move b x ∈ A then help 0 else main (m.move b x) (level i b) := rfl

theorem help_step (b : Bool) (j : Fin B) :
    machine (L:=L) m A o b (help j) =
      if b then
        if h : j.val+1 < B then help ⟨j.val+1,h⟩ else main o 0
      else help 0 := rfl

theorem restart (x : V) (i : Fin L) :
    machine (B:=B) m A o true (main x i) = main (m.move true x) 0 := by
  simp [main_step,due,level]

theorem no_test (w : List Bool) (x : V) (i : Fin L) (short : i.val+w.length < L) :
    ∃ j, run (machine (B:=B) m A o) w (main x i) = main (run m.move w x) j := by
  induction w generalizing x i with
  | nil => exact ⟨i,rfl⟩
  | cons b w ih =>
    rw [List.length_cons] at short
    have good : i.val+1 < L := by omega
    have after : (level i b).val+w.length < L := by
      cases b <;> simp [level,good] <;> omega
    rw [run_cons,main_step,ite_eq_right (fun h ↦ good.ne h.1.2)]
    exact ih _ _ after

theorem kept (w : List Bool) (i : Fin B) (short : i.val+w.length < B) :
    ∃ j, run (machine (L:=L) m A o) w (help i) = help j := by
  induction w generalizing i with
  | nil => exact ⟨i,rfl⟩
  | cons b w ih =>
    rw [List.length_cons] at short
    have good : i.val+1 < B := by omega
    cases b
    · simp only [run_cons,help_step,Bool.false_eq_true, ↓reduceIte]
      exact ih 0 (by simp; omega)
    simp only [run_cons,help_step,↓reduceIte,good]
    exact ih _ (by dsimp; omega)

/-- A block of zeros ascends to a prescribed level, before any test. -/
theorem climb (x : V) (j : ℕ) (hj : j < L) :
    run (machine (L:=L) (B:=B) m A o) (List.replicate j false) (main x 0) =
      main (run m.move (List.replicate j false) x) ⟨j,hj⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ',run_cat,Function.comp_apply,ih (by omega),
      run_cons,run_nil,main_step,ite_eq_right (fun h ↦ hj.ne h.1.2)]
    simp [level,hj,run_cat]

theorem tested (x : V) :
    run (machine (L:=L) (B:=B) m A o) (List.replicate L false) (main x 0) =
      let y := run m.move (List.replicate L false) x
      if y ∈ A then help 0 else main y 0 := by
  have last : L-1 < L := Nat.sub_lt (NeZero.pos L) (by decide)
  have endstep : L-1+1 = L := by omega
  have spl : List.replicate L false = List.replicate (L-1) false ++ [false] := by
    rw [← List.replicate_succ',endstep]
  rw [spl,run_cat,Function.comp_apply,climb m A o x _ last,
    run_cons,run_nil,main_step]
  simp [run_cat,level,due,endstep]

theorem help_zero (j : Fin B) :
    run (machine (L:=L) m A o) (List.replicate L false) (help j) = help 0 := by
  have aux (t : ℕ) : run (machine (L:=L) m A o) (List.replicate t false) (help (0:Fin B)) = help 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ,run_cons]
      exact ih
  have eq : List.replicate L false = false :: List.replicate (L-1) false := by
    rw [← List.replicate_succ,Nat.sub_add_cancel (NeZero.pos L)]
  rw [eq,run_cons]
  exact aux _

end Binary

end Cerny195
