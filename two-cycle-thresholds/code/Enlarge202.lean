/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Even202

/-!
# The last gate of an extension and both parity lower bounds for the second row
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

namespace Rings
open Cerny104

variable {m : ℕ}

/-- Membership in the short row. -/
def bottom : Site m → Prop
  | .inl _ => False
  | .inr _ => True

theorem bottom_card (m : ℕ) : (both (m := m) bottom).card = m-1 := by
  have t : tops (m := m) bottom = ∅ := by ext; simp [bottom]
  have b : bots (m := m) bottom = univ := by ext; simp [bottom]
  rw [both_eq,t,b,card_empty,zero_add,card_univ,Fintype.card_fin]

theorem last_gate (v : List Bool) :
    (∃ k, v = ticks k) ∨ ∃ u k, v = u ++ true :: ticks k := by
  rcases split_word v.reverse with ⟨k,e⟩|⟨k,u,e⟩
  · left
    exact ⟨k,by simpa [ticks] using congrArg List.reverse e⟩
  right
  refine ⟨u.reverse,k,?_⟩
  simpa [ticks] using congrArg List.reverse e

variable [NeZero m] [NeZero (m-1)]

def toBottom (m : ℕ) [NeZero m] [NeZero (m-1)] (v : List Bool) (x : Site m) :=
  bottom (run (act m) v x)

theorem turn_same (k : ℕ) (x : Site m) :
    toBottom m (ticks k) x ↔ bottom x := by
  cases x <;> simp [toBottom,tick_top,tick_bot,bottom]

theorem enter (k : ℕ) (x : Site m) :
    toBottom m (true :: ticks k) x ↔ x = .inl 0 := by
  change toBottom m (ticks k) (act m true x) ↔ _
  rw [turn_same]
  cases x <;> rw [act] <;> split <;> simp_all [bottom]

theorem gate_eq (k : ℕ) (u : List Bool) :
    toBottom m (u ++ true :: ticks k) = fibre u (.inl 0) := by
  ext x
  change bottom (run (act m) (u ++ true :: ticks k) x) ↔ _
  rw [run_cat,Function.comp_apply]
  exact enter k _

theorem enters {v : List Bool} (key : true ∈ v) :
    ∃ u, u.length < v.length ∧ toBottom m v = fibre u (.inl 0) := by
  rcases last_gate v with ⟨k,rfl⟩|⟨u,k,rfl⟩
  · simp [ticks] at key
  refine ⟨u,?_,gate_eq _ _⟩
  rw [List.length_append,List.length_cons]
  omega

theorem need_gate {v : List Bool} (h : m ≤ (both (toBottom m v)).card) :
    true ∈ v := by
  rcases last_gate v with ⟨k,rfl⟩|⟨u,k,rfl⟩
  · have z : toBottom m (ticks k) = bottom := funext fun x ↦ propext (turn_same k x)
    rw [z,bottom_card] at h
    have := NeZero.pos m
    omega
  simp

/-- Even case, in subtraction-free form for m=2l. -/
theorem even_extend {l : ℕ} {v : List Bool} (hl : 2 ≤ l) (hm : m = l+l)
    (h : m ≤ (both (toBottom m v)).card) :
    2*m*l + l + 4 ≤ v.length + 2*m := by
  obtain ⟨u,short,e⟩ := enters (m := m) (need_gate h)
  rw [e] at h
  have := even_zero hl hm h
  omega

/-- Odd case, in subtraction-free form for m=2l-1. -/
theorem odd_extend {l : ℕ} {v : List Bool} (hl : 2 ≤ l) (hm : m+1 = l+l)
    (h : m ≤ (both (toBottom m v)).card) :
    2*m*l + 2 ≤ v.length + 2*m := by
  obtain ⟨u,short,e⟩ := enters (m := m) (need_gate h)
  rw [e] at h
  have := zero_cover (v := u) (m := m) hl (by omega)
  omega

#print axioms even_extend
#print axioms odd_extend
end Rings

end Cerny202.Copies
