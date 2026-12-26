/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Witness166
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Tactic.Linarith

/-!
# Reading the gate in post-shift coordinates
-/

@[expose] public section

namespace Cerny166.Pressure

variable {m : ℕ}

abbrev RingPos (m : ℕ) := Fin (20 * m)

def anchor (x : Fin m) : RingPos m := ⟨x.val, by omega⟩

def Window (i : RingPos m) : Prop := 18 * m ≤ i.val ∧ i.val < 19 * m

instance instDecidableWindow (i : RingPos m) : Decidable (Window i) := by
  unfold Window
  infer_instance

def Expensive (u : RingPos m) : Prop := 17 * m < u.val ∧ u.val < 19 * m

instance instDecidableExpensive (u : RingPos m) : Decidable (Expensive u) := by
  unfold Expensive
  infer_instance

theorem read_expensive (u : RingPos m) (x : Fin m) (hr : Reads u x) : Expensive u := by
  unfold Reads at hr
  unfold Expensive
  split at hr <;> omega

variable [NeZero m]

def shift (u : RingPos m) : Fin m := Fin.ofNat m u.val

theorem shift_anchor (x : Fin m) (u : RingPos m) :
    shift (anchor x + u) = x + shift u := by
  apply Fin.ext
  unfold shift
  rw [Fin.val_ofNat, Fin.val_add, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left m 20),
    Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
  rfl

omit [NeZero m] in
private theorem range_mod {i k : ℕ} (hl : k * m ≤ i) (hu : i < k * m + m) :
    i % m = i - k * m := by
  calc
    i % m = (k * m + (i - k * m)) % m := by rw [Nat.add_sub_of_le hl]
    _ = i - k * m := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- No wrap occurs in the costly interval. Outside it, no anchor reads. -/
theorem window_iff (x : Fin m) (u : RingPos m) :
    Window (anchor x + u) ↔ Reads u (x + shift u) := by
  rw [← shift_anchor]
  unfold Window Reads shift
  rw [Fin.val_ofNat, Fin.val_add]
  change (18 * m ≤ (x.val + u.val) % (20 * m) ∧
          (x.val + u.val) % (20 * m) < 19 * m) ↔
    (if u.val ≤ 18 * m then
       (x.val + u.val) % (20 * m) % m < m + u.val - 18 * m
     else u.val - 18 * m ≤ (x.val + u.val) % (20 * m) % m)
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left m 20)]
  have hmod := Nat.mod_lt (x.val + u.val) (NeZero.pos m)
  by_cases hwrap : x.val + u.val < 20 * m
  · rw [Nat.mod_eq_of_lt hwrap]
    by_cases h₁ : x.val + u.val < 17 * m
    · split <;> omega
    by_cases h₂ : x.val + u.val < 18 * m
    · rw [range_mod (k := 17) (by omega) (by omega)]
      split <;> omega
    by_cases h₃ : x.val + u.val < 19 * m
    · rw [range_mod (k := 18) (by omega) (by omega)]
      split <;> omega
    rw [range_mod (k := 19) (by omega) (by omega)]
    split <;> omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hwrap), Nat.mod_eq_of_lt (by omega :
      x.val + u.val - 20 * m < 20 * m)]
    split <;> omega

theorem active_shift {u : RingPos m} (hu : u.val = 18 * m) : shift u = 0 := by
  apply Fin.ext
  rw [shift, Fin.val_ofNat, hu, Nat.mul_mod_left]
  rfl

omit [NeZero m] in
theorem active_read {u : RingPos m} (hu : u.val = 18 * m) (x : Fin m) :
    Reads u x := by
  unfold Reads
  split <;> omega

#print axioms window_iff

end Cerny166.Pressure
