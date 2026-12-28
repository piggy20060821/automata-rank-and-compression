/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Doubling192

/-!
# Choosing a block length by a dyadic upper estimate on the coordinates
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset
open scoped Classical

/-- The integer count is already too small at a linear multiple of the bit length.
The assumption on the block length itself makes both factors fit the same dyadic box. -/
theorem log_large {q n t : ℕ} (cap : n ≤ 2 ^ t) (room : (q + 1) * (2 * t + 2) ≤ n) :
    let L := (q + 1) * (2 * t + 2)
    (L + 1) * (n * L + 1) ^ q < 2 ^ L := by
  let L := (q + 1) * (2 * t + 2)
  change L ≤ n at room
  change (L + 1) * (n * L + 1) ^ q < 2 ^ L
  have pos : 0 < (2 : ℕ) ^ t := Nat.pow_pos (by omega)
  have fit : 2 ^ t * 2 ^ t + 1 < 2 ^ (2 * t + 2) := by
    rw [pow_add, Nat.mul_comm 2 t, pow_mul, pow_two (2 ^ t)]
    have h : 0 < 2 ^ t * 2 ^ t := Nat.mul_pos pos pos
    omega
  have lo : L + 1 < 2 ^ (2 * t + 2) := by
    have h : L ≤ 2 ^ t * 2 ^ t :=
      (room.trans cap).trans (Nat.le_mul_of_pos_right _ pos)
    exact (Nat.succ_le_succ h).trans_lt fit
  have hi : n * L + 1 ≤ 2 ^ (2 * t + 2) :=
    (Nat.succ_le_succ (Nat.mul_le_mul cap (room.trans cap))).trans fit.le
  calc
    (L + 1) * (n * L + 1) ^ q
        ≤ (L + 1) * (2 ^ (2 * t + 2)) ^ q :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi q)
    _ < 2 ^ (2 * t + 2) * (2 ^ (2 * t + 2)) ^ q :=
      Nat.mul_lt_mul_of_pos_right lo (Nat.pow_pos (Nat.pow_pos (by omega)))
    _ = 2 ^ L := by
      dsimp only [L]
      rw [Nat.mul_comm (q + 1), pow_mul, pow_succ _ q, Nat.mul_comm]

end Cerny192
