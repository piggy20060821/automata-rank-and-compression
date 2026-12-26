/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Basic

/-!
# A witness history on the outer anchors
-/

@[expose] public section

namespace Cerny166.Pressure

/-- Reverse orientation. A cheap inverse shift followed by a costly gate residue. -/
abbrev Step (m : ℕ) := Fin m × Fin (20 * m)

variable {m : ℕ}

/-- A read is tested in anchor coordinates after the clock shift. -/
def Reads (u : Fin (20 * m)) (z : Fin m) : Prop :=
  if u.val ≤ 18 * m then z.val < m + u.val - 18 * m else u.val - 18 * m ≤ z.val

instance instDecidableReads (u : Fin (20 * m)) (z : Fin m) : Decidable (Reads u z) := by
  unfold Reads
  split <;> infer_instance

/-- No split inside the row of z. -/
def Clear (V : ℕ) (u : Fin (20 * m)) (z : Fin m) : Prop :=
  ∀ w : Fin m, w.val / V = z.val / V → (Reads u w ↔ Reads u z)

/-- The inverse row permutation is used exactly on a read. -/
def query (σ : Equiv.Perm (Fin m)) (u : Fin (20 * m)) (z : Fin m) : Fin m :=
  if Reads u z then σ z else z

variable [NeZero m]

def back (σ : Equiv.Perm (Fin m)) (s : Step m) (x : Fin m) : Fin m :=
  query σ s.2 (x + s.1) - Fin.ofNat m s.2.val

def Survives (V : ℕ) (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) :
    List (Step m) → Fin m → Prop
  | [], _ => True
  | s :: l, x =>
      Clear V s.2 (x + s.1) ∧
      (Reads s.2 (x + s.1) → σ (x + s.1) ∉ Y) ∧
      Survives V σ Y l (back σ s x)

def Good (V t : ℕ) (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) : Prop :=
  ∀ l : List (Step m), l.length ≤ t → ∃ x ∈ Y, Survives V σ Y l x

end Cerny166.Pressure
