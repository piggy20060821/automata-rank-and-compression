/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rows202

/-!
# Charging the two rows of the physical fibre of an arbitrary word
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

def fibre (v : List Bool) (y : Site m) (s : Site m) := run (act m) v s = y

theorem rows_rotate (k : ℕ) (v : List Bool) (y : Site m) :
    (tops (fibre (ticks k ++ v) y)).card = (tops (fibre v y)).card ∧
    (bots (fibre (ticks k ++ v) y)).card = (bots (fibre v y)).card := by
  constructor
  · apply card_nbij' (fun i ↦ i-(k : Fin m)) (fun i ↦ i+(k : Fin m))
    · intro i hi
      simpa [fibre,run_cat,tick_top] using hi
    · intro i hi
      simpa [fibre,run_cat,tick_top] using hi
    · intro i _
      exact sub_add_cancel _ _
    · intro i _
      exact add_sub_cancel_right _ _
  · apply card_nbij' (fun i ↦ i-(k : Fin (m-1))) (fun i ↦ i+(k : Fin (m-1)))
    · intro i hi
      simpa [fibre,run_cat,tick_bot] using hi
    · intro i hi
      simpa [fibre,run_cat,tick_bot] using hi
    · intro i _
      exact sub_add_cancel _ _
    · intro i _
      exact add_sub_cancel_right _ _

theorem tick_bound (k : ℕ) (y : Site m) : (both (fibre (ticks k) y)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  simp only [both,mem_filter,mem_univ,true_and,fibre,end_hit] at hi hj
  exact hi.trans hj.symm

/-- Remove the initial clocks of the word while retaining both row counts. -/
theorem inspect {v : List Bool} {y : Site m} (h : 2 ≤ (both (fibre v y)).card) :
    ∃ u B D, Certified u y B D ∧ u.length ≤ v.length ∧
      (tops (fibre v y)).card = (tops (flag B)).card ∧
      (bots (fibre v y)).card = (bots (flag B)).card := by
  rcases split_word v with ⟨k,rfl⟩|⟨k,u,rfl⟩
  · have := tick_bound k y
    omega
  obtain ⟨B,D,hc⟩ := sweep u y
  have eq : fibre (true::u) y = flag B := funext fun s ↦ propext (hc.1 s)
  refine ⟨_,_,_,hc,?_,?_⟩
  · rw [List.length_append]
    omega
  rw [← eq]
  exact rows_rotate _ _ _

omit [NeZero (m-1)] in
theorem rebate_le (y : Site m) : rebate y ≤ m-1 := by
  unfold rebate
  split <;> omega

/-- Every top-row l-fold merger needs at least 2m(l-1)-m+2 physical letters. -/
theorem top_bill {v : List Bool} {y : Site m} {l : ℕ} (hl : 2 ≤ l)
    (hit : l ≤ (tops (fibre v y)).card) : 2*m*l + 2 ≤ v.length + 3*m := by
  have h : 2 ≤ (both (fibre v y)).card := by rw [both_eq]; omega
  obtain ⟨u,B,D,c,short,eq,_⟩ := inspect h
  have z := c.bound
  have t := rebate_le y
  have e := Nat.mul_le_mul_left (2*m) (show l ≤ B.support.card by
    rw [eq] at hit
    exact hit.trans (row_bounds B).1)
  have hm := NeZero.pos m
  omega

/-- A maximal bottom count cannot result from a final growing gate. -/
theorem bot_bill {v : List Bool} {y : Site m} {l : ℕ} (hl : 2 ≤ l)
    (hit : l ≤ (bots (fibre v y)).card) : 2*m*l + 3 ≤ v.length + 3*m := by
  have h : 2 ≤ (both (fibre v y)).card := by rw [both_eq]; omega
  obtain ⟨u,B,D,c,short,_,eq⟩ := inspect h
  rw [eq] at hit
  have t := rebate_le y
  have hm := NeZero.pos m
  rcases Nat.eq_or_lt_of_le (hit.trans (row_bounds B).2) with e|e
  · have z := c.sharp (e ▸ hl) (bottom_last B (by omega))
    rw [e]
    omega
  have z := c.bound
  have a := Nat.mul_le_mul_left (2*m) (show l+1 ≤ B.support.card from e)
  rw [Nat.mul_succ] at a
  omega

/-- The last gate of a reset costs one extra register unit and a positive phase. -/
theorem reset_bill {v : List Bool} {y : Site m} (hm : 3 ≤ m)
    (hit : ∀ s, run (act m) v s = y) :
    2*m*m + 4 ≤ v.length + 3*m := by
  have a : tops (fibre v y) = univ := by ext s; simp [fibre,hit]
  have b : bots (fibre v y) = univ := by ext s; simp [fibre,hit]
  have h : 2 ≤ (both (fibre v y)).card := by
    rw [both_eq,a,b,card_univ,Fintype.card_fin]
    omega
  obtain ⟨u,B,D,c,short,eq,eq'⟩ := inspect h
  rw [a,card_univ,Fintype.card_fin,top_size] at eq
  rw [b,card_univ,Fintype.card_fin] at eq'
  have fullX : B.X = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; exact eq.le)
  have fullB : bots (flag B) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; exact eq'.le)
  have w : B.w := by
    have z : 0 ∈ bots (flag B) := by rw [fullB]; exact mem_univ _
    simpa [flag] using z
  have e : m ≤ B.support.card := eq.le.trans (card_le_card (top_sub B))
  have z := c.sharp (by omega) (Or.inl w)
  have p := B.phase_pos D ⟨w,by rw [fullX]; exact mem_univ _⟩
  have t := rebate_le y
  have q := Nat.mul_le_mul_left (2*m) e
  omega

#print axioms top_bill
#print axioms bot_bill
#print axioms reset_bill
end Rings

end Cerny202.Copies
