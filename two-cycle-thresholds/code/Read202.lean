/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rings202

/-!
# One gate and a block of clocks, with every origin accounted for
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

namespace Rings
open Cerny104
open scoped Fin.NatCast
variable {m : ℕ} [NeZero m] [NeZero (m-1)]

omit [NeZero (m-1)] in
theorem add_top (B : Board m) (k : ℕ) (i : Fin m) (h : i ≠ 0) :
    (B.next k).p+i ∈ (B.next k).X ↔ B.p+(i-(k : Fin m)) ∈ B.X := by
  have a : B.ptr k + i ≠ B.ptr k := by simpa using h
  rw [Board.next_p,Board.next_bit,ite_eq_right a,Board.ptr]
  have e : B.p - (k : Fin m) + i = B.p + (i - (k : Fin m)) := by abel
  rw [e]

theorem Reads.write {B : Board m} {v : List Bool} {y : Site m} (h : Reads B v y)
    (k : ℕ) : Reads (B.next k) (true :: (ticks k ++ v)) y := by
  rintro (i|j) <;> rw [run_cons,run_cat,Function.comp_apply,act,h,flag]
  · by_cases z : i = 0
    · subst i
      rw [ite_eq_left rfl,tick_bot,flag_source,add_zero,Board.next_p,Board.next_bit,
        ite_eq_left rfl]
    rw [ite_eq_right z,tick_top,flag,add_top _ _ _ z]
  by_cases z : j = 0
  · rw [ite_eq_left z,ite_eq_left z,tick_top,flag,Board.next_w,Board.ptr,
      zero_sub,sub_eq_add_neg]
  rw [ite_eq_right z,ite_eq_right z,tick_top,flag,add_top _ _ _ (lift_ne _)]

/-- The effective terminal after the trailing rotation. -/
def endpoint (k : ℕ) : Site m → Site m
  | .inl i => .inl (i+(k : Fin m))
  | .inr i => .inr (i+(k : Fin (m-1)))

theorem end_hit (k : ℕ) (x y : Site m) :
    run (act m) (ticks k) x = y ↔ x = endpoint k y := by
  cases x <;> cases y <;> simp [tick_top,tick_bot,endpoint,sub_eq_iff_eq_add]

/-- At the first reverse gate at most one column is occupied.
An unreachable output is represented by the empty register. -/
def seed : Site m → Board m
  | .inl i => ⟨-i, if i = 0 then ∅ else {0}, i = 0⟩
  | .inr j => ⟨0, if j = 0 then {0} else ∅, False⟩

theorem initial (x y : Site m) : act m true x = y ↔ flag (seed y) x := by
  rcases x with i|j <;> rcases y with a|b
  · by_cases h : i = 0 <;> by_cases z : a = 0 <;>
      simp [flag,seed,act,h,z,neg_add_eq_zero,eq_comm]
  · by_cases h : i = 0 <;> by_cases z : b = 0 <;> simp [flag,seed,act,h,z,eq_comm]
  · by_cases h : j = 0 <;> by_cases z : a = 0 <;>
      simp [flag,seed,act,h,z,neg_add_eq_zero,lift_ne] <;> grind
  · by_cases h : j = 0 <;> by_cases z : b = 0 <;> simp [flag,seed,act,h,z,lift_ne]

theorem read_seed (k : ℕ) (y : Site m) :
    Reads (seed (endpoint k y)) (true :: ticks k) y := by
  intro x
  rw [run_cons,end_hit,initial]

theorem seed_bound (y : Site m) : (seed y).support ⊆ {0} := by
  rcases y with i|j
  · by_cases h : i = 0 <;> simp [Board.support,seed,h]
  by_cases h : j = 0 <;> simp [Board.support,seed,h]

theorem no_double (y : Site m) : ¬((seed y).w ∧ (seed y).p ∈ (seed y).X) := by
  rcases y with i|j
  · by_cases h : i = 0 <;> simp [seed,h]
  simp [seed]

omit [NeZero (m-1)] in
/-- The special top terminal incurs no initial slack. -/
def rebate (y : Site m) : ℕ := if y = .inl 0 then 0 else m-1

theorem seed_phase (k : ℕ) (y : Site m) :
    (seed (endpoint k y)).phase 0 ≤ rebate y + k := by
  unfold rebate
  split
  · rename_i h
    subst y
    rw [endpoint,Board.phase,ite_eq_right (fun h ↦ no_double _ h.2)]
    simp only [seed,zero_add,zero_sub,neg_neg,Fin.val_natCast]
    exact Nat.mod_le _ _
  have a := (seed (endpoint k y)).phase_lt 0 (no_double _)
  omega

#print axioms Reads.write
#print axioms seed_phase
end Rings

end Cerny202.Copies
