/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Laws202

/-!
# Saving the last partial rotation when both rows are tight
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

namespace Rings

variable {m l : ℕ} [NeZero m] [NeZero (m-1)] {B : Board m} {D : Fin m}

omit [NeZero m] [NeZero (m-1)] in
theorem dense (h : B.covers D) (e : D.val+1 = B.support.card)
    {x : Fin m} (le : x.val ≤ D.val) : x ∈ B.support := by
  have j : B.support.image Fin.val ⊆ range (D.val+1) := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.lt_succ_of_le (h y hy))
  have z := eq_of_subset_of_card_le j (by
    rw [card_image_of_injective _ Fin.val_injective,card_range,e])
  have a : x.val ∈ B.support.image Fin.val := by
    rw [z]
    exact mem_range.mpr (by omega)
  obtain ⟨y,hy,t⟩ := mem_image.mp a
  exact Fin.ext t ▸ hy

theorem tight_phase (hl : 2 ≤ l) (hm : m = l+l)
    (h : B.covers D) (e : D.val+1 = B.support.card) (size : B.support.card = l)
    (lo : B.support.card ≤ (bots (flag B)).card) (hi : B.support.card ≤ B.X.card) :
    l+1 ≤ B.phase D := by
  obtain ⟨out,w⟩ := bottom_tight B lo
  have ep : D.val < (B.p+1).val := by
    by_contra! le
    exact out (dense h e le)
  rw [Fin.val_add,one_val] at ep
  have bp := B.p.isLt
  have pl : B.p.val+1 < m := by
    by_contra! ge
    rw [show B.p.val+1=m by omega,Nat.mod_self] at ep
    omega
  rw [Nat.mod_eq_of_lt pl] at ep
  by_cases eq : D = B.p
  · have p : B.p ∈ B.support := dense h e (by rw [eq])
    have j : B.p ∈ B.X := by rw [eq_of_subset_of_card_le (top_sub B) hi]; exact p
    rw [Board.phase,ite_eq_left ⟨eq,w p,j⟩]
    omega
  have q : D.val < B.p.val := by
    have ne : D.val ≠ B.p.val := mt Fin.ext eq
    omega
  rw [Board.phase,ite_eq_right (fun z ↦ eq z.1),Fin.val_sub,
    Nat.mod_eq_of_lt (show m-B.p.val+D.val < m by omega)]
  omega

theorem at_zero {v : List Bool} (c : Certified v (.inl 0) B D)
    (hl : 2 ≤ l) (hm : m = l+l) (lo : B.support.card ≤ (bots (flag B)).card)
    (hi : B.support.card ≤ B.X.card) (size : B.support.card = l) :
    2*m*l + l + 3 ≤ v.length + 2*m := by
  have c0 : rebate (m := m) (.inl 0) = 0 := by simp [rebate]
  have two : 2 ≤ B.support.card := by omega
  have last := bottom_last B lo
  have e := c.2.1
  have r := B.width e
  by_cases full : D.val+1 = B.support.card
  · have phase := tight_phase hl hm e full size lo hi
    have a := c.sharp two last
    rw [c0,size] at a
    omega
  have big : l ≤ D.val := by omega
  have a := c.2.2.2 two last
  rw [c0,Board.bill,size] at a
  have t := Nat.mul_le_mul_left (m-1) big
  have t' := Nat.succ_mul (m-1) l
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (NeZero.pos m)] at t'
  rw [Nat.mul_assoc]
  omega

theorem even_zero {v : List Bool} (hl : 2 ≤ l) (hm : m = l+l)
    (hit : m ≤ (both (fibre (m := m) v (.inl 0))).card) :
    2*m*l + l + 3 ≤ v.length + 2*m := by
  obtain ⟨u,F,D',c,short,t,b⟩ := inspect (le_trans (by omega : 2 ≤ m) hit)
  rw [both_eq,t,b] at hit
  obtain ⟨z,z'⟩ := row_bounds F
  by_cases ex : F.support.card = l
  · have lo : F.support.card ≤ (bots (flag F)).card := by omega
    have hi : F.support.card ≤ F.X.card := by rw [← top_size]; omega
    have h := at_zero c hl hm lo hi ex
    omega
  have big : l+1 ≤ F.support.card := by omega
  have d := Nat.mul_le_mul_left (2*m) big
  rw [Nat.mul_succ] at d
  have a := c.bound
  simp only [rebate,ite_true] at a
  omega

theorem zero_cover {v : List Bool} (hl : 2 ≤ l)
    (hit : 2*l ≤ (both (fibre (m := m) v (.inl 0))).card + 1) :
    2*m*l + 1 ≤ v.length + 2*m := by
  obtain ⟨u,F,D',c,short,t,b⟩ := inspect (v := v) (y := (Sum.inl 0 : Site m)) (by omega)
  rw [both_eq,t,b] at hit
  obtain ⟨z,z'⟩ := row_bounds F
  have big : l ≤ F.support.card := by omega
  have d := Nat.mul_le_mul_left (2*m) big
  have a := c.bound
  simp only [rebate,ite_true] at a
  omega

#print axioms even_zero
#print axioms zero_cover
end Rings

end Cerny202.Copies
