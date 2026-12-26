/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Shift166
public import Exit104
public import Mathlib.Data.Fintype.Sum

/-!
# Two actual rings and a chain of protected labels
-/

@[expose] public section

namespace Cerny166.Pressure

open Cerny104

abbrev State (m L : ℕ) := Fin L ⊕ RingPos m ⊕ RingPos m

variable {m L : ℕ}

def q (m : ℕ) (i : Fin L) : State m L := Sum.inl i
def G (L : ℕ) (i : RingPos m) : State m L := Sum.inr (Sum.inl i)
def O (L : ℕ) (i : RingPos m) : State m L := Sum.inr (Sum.inr i)
def Oa (L : ℕ) (i : Fin m) : State m L := O L (anchor i)

theorem state_card (m L : ℕ) : Fintype.card (State m L) = 40 * m + L := by
  simp only [State, RingPos, Fintype.card_sum, Fintype.card_fin]
  omega

def ticks (n : ℕ) : List Bool := List.replicate n true
def block (n : ℕ) : List Bool := ticks n ++ [false]

@[simp] theorem ticks_length (n : ℕ) : (ticks n).length = n := by simp [ticks]
@[simp] theorem block_length (n : ℕ) : (block n).length = n + 1 := by simp [block]

variable [NeZero m]

def next (m : ℕ) [NeZero m] (i : Fin L) : State m L :=
  if h : i.val + 1 < L then q m ⟨i.val + 1, h⟩ else G L 0

def clock : State m L → State m L
  | .inl i => q m i
  | .inr (.inl i) => G L (i + 1)
  | .inr (.inr i) => O L (i + 1)

variable [NeZero L] (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m))

def gate (L : ℕ) [NeZero L] : State m L → State m L
  | .inl i => next m i
  | .inr (.inl i) => if i.val = 18 * m then Oa L 0 else q m 0
  | .inr (.inr i) =>
    if Window i then
      if shift i ∈ Y then q m 0 else Oa L (σ.symm (shift i))
    else Oa L (shift i)

def act (L : ℕ) [NeZero L] (b : Bool) : State m L → State m L :=
  if b then clock else gate σ Y L

@[simp] theorem ticks_q (i : Fin L) (n : ℕ) :
    run (act σ Y L) (ticks n) (q m i) = q m i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ticks, List.replicate_succ, run_cons]
    exact ih

omit [NeZero L] in
theorem clock_succ (n : ℕ) :
    Fin.ofNat (20 * m) (n + 1) = Fin.ofNat (20 * m) n + 1 := by
  have hm := NeZero.pos m
  have hv : (1 : Fin (20 * m)).val = 1 := by
    change 1 % (20 * m) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.ofNat_add, hv]

theorem ticks_G (i : RingPos m) (n : ℕ) :
    run (act σ Y L) (ticks n) (G L i) = G L (i + Fin.ofNat (20 * m) n) := by
  induction n generalizing i with
  | zero => simp [ticks, Fin.ofNat_eq_cast]
  | succ n ih =>
    rw [ticks, List.replicate_succ, run_cons]
    change run (act σ Y L) (ticks n) (G L (i + 1)) = _
    rw [ih, clock_succ, add_assoc,
      add_comm (1 : RingPos m)]

theorem ticks_O (i : RingPos m) (n : ℕ) :
    run (act σ Y L) (ticks n) (O L i) = O L (i + Fin.ofNat (20 * m) n) := by
  induction n generalizing i with
  | zero => simp [ticks, Fin.ofNat_eq_cast]
  | succ n ih =>
    rw [ticks, List.replicate_succ, run_cons]
    change run (act σ Y L) (ticks n) (O L (i + 1)) = _
    rw [ih, clock_succ, add_assoc,
      add_comm (1 : RingPos m)]

@[simp] theorem block_q (i : Fin L) (n : ℕ) :
    run (act σ Y L) (block n) (q m i) = next m i := by
  rw [block, run_cat, Function.comp_apply, ticks_q]
  rfl

theorem block_G (n : ℕ) :
    run (act σ Y L) (block n) (G L 0) =
      if n % (20 * m) = 18 * m then Oa L 0 else q m 0 := by
  rw [block, run_cat, Function.comp_apply, ticks_G, zero_add]
  change (if (Fin.ofNat (20 * m) n).val = 18 * m then Oa L 0 else q m 0) = _
  rw [Fin.val_ofNat]

theorem block_Oa (n : ℕ) (x : Fin m) :
    let u := Fin.ofNat (20 * m) n
    let z := x + shift u
    run (act σ Y L) (block n) (Oa L x) =
      if Reads u z then
        if z ∈ Y then q m 0 else Oa L (σ.symm z)
      else Oa L z := by
  intro u z
  rw [block, run_cat, Function.comp_apply, Oa, ticks_O]
  change (if Window (anchor x + u) then
    if shift (anchor x + u) ∈ Y then q m 0 else Oa L (σ.symm (shift (anchor x + u)))
    else Oa L (shift (anchor x + u))) = _
  simp only [window_iff, shift_anchor, z]

#print axioms state_card
#print axioms block_Oa

end Cerny166.Pressure
