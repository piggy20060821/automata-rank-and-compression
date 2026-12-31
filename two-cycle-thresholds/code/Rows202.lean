/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Sweep202
public import Mathlib.Data.Fintype.Sum

/-!
# Physical row counts and extremal conditions at the pointer
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

namespace Rings
open Cerny104

variable {m : ℕ}

def tops (P : Site m → Prop) := univ.filter (fun i ↦ P (.inl i))

def bots (P : Site m → Prop) := univ.filter (fun i ↦ P (.inr i))

def both (P : Site m → Prop) := univ.filter P

@[simp] theorem mem_tops (P : Site m → Prop) {i : Fin m} :
    i ∈ tops P ↔ P (.inl i) := by simp [tops]

@[simp] theorem mem_bots (P : Site m → Prop) {i : Fin (m-1)} :
    i ∈ bots P ↔ P (.inr i) := by simp [bots]

theorem both_eq (P : Site m → Prop) :
    (both P).card = (tops P).card + (bots P).card := by
  have e : both P = (tops P).image Sum.inl ∪ (bots P).image Sum.inr := by
    ext i
    cases i <;> simp [both]
  have d : Disjoint ((tops P).image (@Sum.inl (Fin m) (Fin (m-1))))
      ((bots P).image Sum.inr) := by
    rw [disjoint_left]
    intro a h hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp at hx
  rw [e,card_union_of_disjoint d,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective]

variable [NeZero m] [NeZero (m-1)]

theorem one_val (m : ℕ) [NeZero m] [NeZero (m-1)] : (1 : Fin m).val = 1 := by
  have h := NeZero.pos (m-1)
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]

/-- Map each bottom origin to its column index before the change of origin. -/
def col (i : Fin (m-1)) : Fin m := if i = 0 then 0 else lift i

theorem col_inj : Function.Injective (col (m := m)) := by
  intro i j e
  by_cases a : i = 0 <;> by_cases b : j = 0 <;>
    simp [col,a,b,lift_ne,Ne.symm (lift_ne _)] at e
  · exact a.trans b.symm
  exact lift_inj e

theorem col_ne (i : Fin (m-1)) : col (m := m) i ≠ 1 := by
  intro e
  have x := congrArg Fin.val e
  rw [one_val,col] at x
  split at x
  · rw [Fin.val_zero] at x
    omega
  · rename_i h
    rw [lift_val] at x
    have := Fin.val_ne_zero_iff.mpr h
    omega

theorem col_zero (i : Fin (m-1)) : col (m := m) i = 0 → i = 0 := by
  intro h
  apply col_inj (m := m)
  rw [h]
  simp [col]

variable (B : Board m)

theorem top_image :
    (tops (flag B)).image (fun i ↦ B.p+i) = B.X := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_tops _).mp hi
  intro hx
  refine mem_image.mpr ⟨x-B.p,(mem_tops _).mpr ?_,by abel⟩
  rw [flag,add_sub_cancel]
  exact hx

theorem top_size : (tops (flag B)).card = B.X.card := by
  conv_rhs => rw [← top_image B]
  exact (card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)).symm

omit [NeZero m] [NeZero (m-1)] in
theorem top_sub : B.X ⊆ B.support := fun _ hx ↦ (B.mem).mpr (Or.inl hx)

/-- Labels of lower origins that are present. -/
def low : Finset (Fin m) := (bots (flag B)).image (fun i ↦ B.p+col (m := m) i)

theorem low_size : (low B).card = (bots (flag B)).card := by
  exact card_image_of_injective _ (fun _ _ h ↦ col_inj (add_left_cancel h))

theorem low_sub : low B ⊆ B.support := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [mem_bots,flag] at hi
  by_cases e : i = 0
  · simp [e,col]
    exact Or.inr (by simpa [e] using hi)
  rw [col,ite_eq_right e]
  exact top_sub B (by simpa [e] using hi)

theorem next_out : B.p+1 ∉ low B := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  exact col_ne i (add_left_cancel hi)

theorem low_w (h : B.p ∈ low B) : B.w := by
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  have e0 : i = 0 := col_zero (m := m) i (by simpa using e)
  simpa [e0,flag] using hi

theorem row_bounds :
    (tops (flag B)).card ≤ B.support.card ∧ (bots (flag B)).card ≤ B.support.card := by
  rw [top_size,← low_size]
  exact ⟨card_le_card (top_sub B),card_le_card (low_sub B)⟩

theorem bottom_tight (h : B.support.card ≤ (bots (flag B)).card) :
    B.p + 1 ∉ B.support ∧ (B.p ∈ B.support → B.w) := by
  rw [← low_size] at h
  rw [← eq_of_subset_of_card_le (low_sub B) h]
  exact ⟨next_out B,low_w B⟩

theorem bottom_last (h : B.support.card ≤ (bots (flag B)).card) :
    B.w ∨ B.p ∉ B.X := by
  by_cases a : B.p ∈ B.X
  · exact Or.inl ((bottom_tight B h).2 (top_sub B a))
  exact Or.inr a

#print axioms both_eq
#print axioms bottom_last
end Rings

end Cerny202.Copies
