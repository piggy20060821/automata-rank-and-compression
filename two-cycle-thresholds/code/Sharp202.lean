/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Attain202

/-!
# Exact reset, row-merging and parity-specific enlargement times
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

namespace Rings
open Cerny104

/-- An actual Boolean word meets P with exactly the stated length,
and every Boolean word meeting P costs at least that much. -/
def Sharp (P : List Bool → Prop) (t : ℕ) : Prop :=
  (∃ v, P v ∧ v.length = t) ∧ ∀ w, P w → t ≤ w.length

variable {m l : ℕ} [NeZero m] [NeZero (m-1)]

def topGoal (m l : ℕ) [NeZero m] [NeZero (m-1)] (v : List Bool) :=
  ∃ y : Site m, l ≤ (tops (fibre v y)).card

def botGoal (m l : ℕ) [NeZero m] [NeZero (m-1)] (v : List Bool) :=
  ∃ y : Site m, l ≤ (bots (fibre v y)).card

def reset (m : ℕ) [NeZero m] [NeZero (m-1)] (v : List Bool) :=
  ∃ y : Site m, ∀ s, run (act m) v s = y

def expands (m : ℕ) [NeZero m] [NeZero (m-1)] (v : List Bool) :=
  (both (m := m) bottom).card < (both (toBottom m v)).card

omit [NeZero m] [NeZero (m-1)] in
theorem reach_price (hm : 3 ≤ m) (hl : 2 ≤ l) :
    (reach m (l-2)).length + 3*m = 2*m*l + 2 := by
  have a := Nat.mul_add (2*m) (l-2) 2
  rw [Nat.sub_add_cancel hl] at a
  rw [reach_length _ _ hm]
  omega

theorem exact_top (hm : 3 ≤ m) (hl : 2 ≤ l) (e : l ≤ m) :
    Sharp (topGoal m l) (2*m*l+2-3*m) := by
  constructor
  · refine ⟨reach m (l-2),⟨target m,?_⟩,?_⟩
    · rw [top_reach hm (by omega)]
      omega
    have := reach_price hm hl
    omega
  rintro v ⟨y,h⟩
  have := top_bill hl h
  omega

theorem exact_bot (hm : 3 ≤ m) (hl : 2 ≤ l) (e : l < m) :
    Sharp (botGoal m l) (2*m*l+3-3*m) := by
  constructor
  · refine ⟨true :: reach m (l-2),⟨target m,?_⟩,?_⟩
    · have := bottom_reach (j := l-2) hm (by omega)
      exact le_trans (by omega) this
    have := reach_price hm hl
    rw [List.length_cons]
    omega
  rintro v ⟨y,h⟩
  have := bot_bill hl h
  omega

theorem exact_bottom (hm : 3 ≤ m) :
    Sharp (fun v ↦ ∃ y : Site m, ∀ i, run (act m) v (.inr i) = y)
      (2*m*m + 3 - 5*m) := by
  have e : (fun v ↦ ∃ y : Site m, ∀ i, run (act m) v (.inr i) = y) =
      botGoal m (m-1) := by
    ext v
    unfold botGoal
    apply exists_congr
    intro y
    constructor
    · intro h
      have full : bots (fibre v y) = univ := by ext; simp [fibre,h]
      rw [full,card_univ,Fintype.card_fin]
    intro h i
    have full : bots (fibre v y) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; exact h)
    exact (mem_bots _).mp (show i ∈ bots (fibre v y) by rw [full]; exact mem_univ _)
  have mul := Nat.mul_add (2*m) (m-1) 1
  rw [Nat.sub_add_cancel (by omega),Nat.mul_one] at mul
  rw [e,show 2*m*m + 3 - 5*m = 2*m*(m-1) + 3 - 3*m by omega]
  exact exact_bot hm (by omega) (by omega)

theorem exact_reset (hm : 3 ≤ m) :
    Sharp (reset m) (2*m*m+4-3*m) := by
  constructor
  · refine ⟨_,⟨_,reset_word hm⟩,?_⟩
    rw [List.length_cons,List.length_append,len_ticks]
    have := reach_price hm (show 2 ≤ m by omega)
    omega
  rintro v ⟨y,h⟩
  have := reset_bill hm h
  omega

theorem expands_iff (v : List Bool) :
    expands m v ↔ m ≤ (both (toBottom m v)).card := by
  have := NeZero.pos m
  rw [expands,bottom_card]
  omega

theorem exact_even (hl : 2 ≤ l) (hm : m = l+l) :
    Sharp (expands m) (m*m + 4 - 3*l) := by
  have a : 2*m*l = m*m := by
    calc
      2*m*l = m*(l+l) := by ring
      _ = m*m := by rw [← hm]
  constructor
  · let j := l-2
    have e : j+2 = l := Nat.sub_add_cancel hl
    refine ⟨finish m (true :: (ticks (j+3) ++ reach m j)), (expands_iff _).mpr ?_,?_⟩
    · exact many_even (by omega)
    rw [finish_length,List.length_cons,List.length_append,len_ticks]
    have h := reach_price (show 3 ≤ m by omega) hl
    change (reach m j).length + 3*m = _ at h
    omega
  intro v hv
  have := even_extend hl hm ((expands_iff _).mp hv)
  omega

theorem exact_odd (hl : 2 ≤ l) (hm : m+1 = l+l) :
    Sharp (expands m) (m*m + 2 - m) := by
  have a : 2*m*l = m*m+m := by
    calc
      2*m*l = m*(l+l) := by ring
      _ = m*m+m := by rw [← hm,Nat.mul_succ]
  constructor
  · refine ⟨finish m (reach m (l-2)), (expands_iff _).mpr ?_,?_⟩
    · have := many_odd (m := m) (j := l-2) (by omega) (by omega)
      omega
    rw [finish_length]
    have h := reach_price (show 3 ≤ m by omega) hl
    omega
  intro v hv
  have := odd_extend hl hm ((expands_iff _).mp hv)
  omega

#print axioms exact_top
#print axioms exact_bot
#print axioms exact_bottom
#print axioms exact_reset
#print axioms exact_even
#print axioms exact_odd
end Rings

end Cerny202.Copies
