/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Height202

/-!
# The two clocks and the transposition gate on actual states
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

namespace Rings
open Cerny104
open scoped Fin.NatCast

/-- State labels are distances to the last position of the corresponding row. -/
abbrev Site (m : ℕ) := Sum (Fin m) (Fin (m-1))

variable {m : ℕ}

/-- A nonzero lower position has the following label on the upper row. -/
def lift (j : Fin (m-1)) : Fin m := ⟨j.val+1,by omega⟩

theorem lift_val (j : Fin (m-1)) : (lift j).val = j.val+1 := rfl

theorem lift_inj : Function.Injective (@lift m) := by
  intro i j h
  have e := congrArg Fin.val h
  rw [lift_val,lift_val] at e
  exact Fin.ext (by omega)

variable [NeZero m]

theorem lift_ne (j : Fin (m-1)) : lift j ≠ 0 :=
  Fin.val_ne_zero_iff.mp (by rw [lift_val]; omega)

/-- A rotation word. -/
def ticks (k : ℕ) := List.replicate k false

@[simp] theorem len_ticks (k : ℕ) : (ticks k).length = k := List.length_replicate

variable [NeZero (m-1)]

/-- The letter false rotates both rows, and true is the gate. -/
def act (m : ℕ) [NeZero m] [NeZero (m-1)] : Bool → Site m → Site m
  | false, .inl i => .inl (i-1)
  | false, .inr i => .inr (i-1)
  | true, .inl i => if i = 0 then .inr 0 else .inl i
  | true, .inr j => if j = 0 then .inl 0 else .inl (lift j)

theorem tick_top (i : Fin m) (k : ℕ) :
    run (act m) (ticks k) (.inl i) = .inl (i-(k : Fin m)) := by
  induction k generalizing i with
  | zero => simp [ticks]
  | succ k ih =>
    rw [show ticks (k+1) = false :: ticks k from List.replicate_succ,run_cons,act,ih]
    rw [Board.castSum]
    change Sum.inl (i-1-(k : Fin m)) = (Sum.inl (i-((k : Fin m)+1)) : Site m)
    congr 1
    abel

theorem tick_bot (i : Fin (m-1)) (k : ℕ) :
    run (act m) (ticks k) (.inr i) = .inr (i-(k : Fin (m-1))) := by
  induction k generalizing i with
  | zero => simp [ticks]
  | succ k ih =>
    rw [show ticks (k+1) = false :: ticks k from List.replicate_succ,run_cons,act,ih]
    rw [Board.castSum]
    change Sum.inr (i-1-(k : Fin (m-1))) =
      (Sum.inr (i-((k : Fin (m-1))+1)) : Site m)
    congr 1
    abel

/-- The state set represented by the two registers. -/
def flag (B : Board m) : Site m → Prop
  | .inl i => B.p+i ∈ B.X
  | .inr j => if j = 0 then B.w else B.p+lift j ∈ B.X

/-- The register represents exactly one fibre, including all its origins. -/
def Reads (B : Board m) (v : List Bool) (y : Site m) : Prop :=
  ∀ s, run (act m) v s = y ↔ flag B s

omit [NeZero m] in
theorem zero_iff (k : ℕ) :
    (0 - (k : Fin (m-1))) = 0 ↔ k % (m-1) = 0 := by
  rw [sub_eq_zero,eq_comm,← Fin.val_eq_zero_iff,Fin.val_natCast]

theorem lift_step {k : ℕ} (h : k%(m-1) ≠ 0) :
    lift (m := m) (0 - (k : Fin (m-1))) = 0 - ((k%(m-1) : ℕ) : Fin m) := by
  have b := Nat.mod_lt k (NeZero.pos (m-1))
  apply Fin.ext
  rw [lift_val,Fin.val_sub,Fin.val_sub,Fin.val_natCast,Fin.val_natCast,Fin.val_zero,
    Fin.val_zero,add_zero,add_zero,Nat.mod_eq_of_lt (show k%(m-1) < m by omega)]
  rw [Nat.mod_eq_of_lt (show m-1-k%(m-1) < m-1 by omega),
    Nat.mod_eq_of_lt (show m-k%(m-1) < m by omega)]
  omega

theorem flag_source (B : Board m) (k : ℕ) :
    flag B (.inr (0-(k : Fin (m-1)))) ↔ B.read k := by
  rw [flag,Board.read]
  by_cases r : k % (m-1) = 0
  · rw [ite_eq_left ((zero_iff k).mpr r),ite_eq_left r]
  rw [ite_eq_right (mt (zero_iff k).mp r),ite_eq_right r,lift_step r,Board.source_eq,
    zero_sub,sub_eq_add_neg]

#print axioms flag_source
end Rings

end Cerny202.Copies
