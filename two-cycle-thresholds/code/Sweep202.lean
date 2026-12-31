/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Read202

/-!
# An exact certificate for the fibre of an arbitrary word starting at a gate
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

namespace Rings
open Cerny104

theorem split_word (v : List Bool) :
    (∃ k, v = ticks k) ∨ ∃ k u, v = ticks k ++ true :: u := by
  induction v with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons a v ih =>
    cases a
    · rcases ih with ⟨k,rfl⟩|⟨k,u,rfl⟩
      · exact Or.inl ⟨k+1,List.replicate_succ.symm⟩
      right
      refine ⟨k+1,u,?_⟩
      simp [ticks,List.replicate_succ]
    exact Or.inr ⟨0,v,rfl⟩

variable {m : ℕ} [NeZero m] [NeZero (m-1)]

/-- The last nongrowing gate is charged separately when it is forced. -/
def Certified (v : List Bool) (y : Site m) (B : Board m) (D : Fin m) :=
  Reads B v y ∧ B.covers D ∧
  B.bill D ≤ v.length + m + rebate y ∧
  (2 ≤ B.support.card → B.w ∨ B.p ∉ B.X →
    B.bill D + 1 ≤ v.length + m + rebate y)

theorem seed_paid (k : ℕ) (y : Site m) :
    Certified (true :: ticks k) y (seed (endpoint k y)) 0 := by
  have h := seed_bound (endpoint k y)
  have z := card_le_card h
  rw [card_singleton] at z
  refine ⟨read_seed k y,?_,?_,by omega⟩
  · intro x hx
    rw [mem_singleton.mp (h hx)]
  · have a := seed_phase k y
    have t := Nat.mul_le_mul_left m z
    rw [Nat.mul_one] at t
    rw [Board.bill,Fin.val_zero,Nat.mul_zero,List.length_cons,len_ticks]
    omega

theorem Certified.prepend {v : List Bool} {y : Site m} {B : Board m} {D : Fin m}
    (h : Certified v y B D) (k : ℕ) :
    Certified (true :: (ticks k ++ v)) y (B.next k) (B.front D k) := by
  obtain ⟨h,c,e,_⟩ := h
  refine ⟨h.write k,B.front_covers c,?_,?_⟩
  · rw [List.length_cons,List.length_append,len_ticks]
    have a := B.payable k c
    omega
  intro _ last
  rw [List.length_cons,List.length_append,len_ticks]
  have a := B.premium k c last
  omega

/-- Decompose a word with any number of true gates and any intervening lengths. -/
theorem sweep (v : List Bool) (y : Site m) :
    ∃ B D, Certified (true :: v) y B D := by
  rcases split_word v with ⟨k,rfl⟩|⟨k,u,e⟩
  · exact ⟨_,_,seed_paid k y⟩
  · obtain ⟨B,D,h⟩ := sweep u y
    rw [e]
    exact ⟨_,_,h.prepend k⟩
termination_by v.length
decreasing_by rw [e,List.length_append,List.length_cons]; omega

theorem Certified.bound {v : List Bool} {y : Site m} {B : Board m} {D : Fin m}
    (h : Certified v y B D) :
    2*m*B.support.card + B.phase D + 1 ≤ v.length + 2*m + rebate y := by
  have a := B.cost_floor h.2.1
  have z := h.2.2.1
  omega

theorem Certified.sharp {v : List Bool} {y : Site m} {B : Board m} {D : Fin m}
    (h : Certified v y B D)
    (two : 2 ≤ B.support.card) (last : B.w ∨ B.p ∉ B.X) :
    2*m*B.support.card + B.phase D + 2 ≤ v.length + 2*m + rebate y := by
  have a := B.cost_floor h.2.1
  have z := h.2.2.2 two last
  omega

#print axioms sweep
#print axioms Certified.sharp
end Rings

end Cerny202.Copies
