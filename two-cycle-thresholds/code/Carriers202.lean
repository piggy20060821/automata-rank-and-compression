/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Visit202

/-!
# Counting the lower row on every filled interval of labels
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

namespace Rings
open Cerny104
open scoped Fin.NatCast
variable {m j : ℕ} [NeZero m] [NeZero (m-1)]

theorem col_onto {i : Fin m} (h : i ≠ 0) (e : i ≠ 1) :
    ∃ t : Fin (m-1), t ≠ 0 ∧ lift t = i := by
  have hi := Fin.val_ne_zero_iff.mpr h
  have hv : i.val ≠ 1 := by
    intro hh
    exact e (Fin.ext (hh.trans (one_val m).symm))
  refine ⟨⟨i.val-1,by omega⟩,?_,?_⟩
  · rw [← Fin.val_ne_zero_iff]
    change i.val - 1 ≠ 0
    omega
  apply Fin.ext
  rw [lift_val]
  change i.val - 1 + 1 = i.val
  omega

/-- The bottom labels away from the two exceptional positions. -/
theorem in_low {B : Board m} {x : Fin m} (h : x ∈ B.X)
    (a : x ≠ B.p) (b : x ≠ B.p+1) : x ∈ low B := by
  obtain ⟨t,t0,et⟩ := col_onto (i := x-B.p) (sub_ne_zero.mpr a)
    (fun r ↦ b (by rw [← r]; abel))
  have k : B.p + lift t = x := by rw [et]; abel
  refine mem_image.mpr ⟨t,?_,?_⟩
  · rw [mem_bots,flag,ite_eq_right t0,k]
    exact h
  rw [col,ite_eq_right t0,k]

theorem low_ptr {B : Board m} (h : B.w) : B.p ∈ low B := by
  refine mem_image.mpr ⟨0,?_,?_⟩
  · simpa [flag] using h
  simp [col]

theorem low_off {B : Board m} (h : B.p+1 ∉ B.X) :
    B.X.erase B.p ⊆ low B := by
  intro x hx
  obtain ⟨a,c⟩ := mem_erase.mp hx
  exact in_low c a (fun e ↦ h (e ▸ c))

/-- Prepending a zero-clock gate pushes a full column into the spare. -/
theorem low_swap {B : Board m} (h : B.p+1 ∉ B.X) : B.X ⊆ low (B.next 0) := by
  have p : (B.next 0).p = B.p := by rw [Board.next_p,Board.ptr,Fin.natCast_zero,sub_zero]
  intro x hx
  by_cases a : x = (B.next 0).p
  · rw [a]
    apply low_ptr
    rw [Board.next_w,← Board.next_p,← a]
    exact hx
  have b : x ≠ (B.next 0).p+1 := by rw [p]; exact fun e ↦ h (e ▸ hx)
  apply in_low _ a b
  rw [Board.next_p] at a
  rw [Board.next_bit,ite_eq_right a]
  exact hx

/-- For a gap k at whose new pointer both neighbouring columns were absent,
every old label is present in both rows. -/
theorem keep_all {B : Board m} {k : ℕ} (a : B.ptr k ∉ B.X) (b : B.ptr k+1 ∉ B.X) :
    B.X ⊆ (B.next k).X ∧ B.X ⊆ low (B.next k) := by
  have e : B.X ⊆ (B.next k).X := by
    intro x hx
    rw [Board.next_bit,ite_eq_right (show x ≠ B.ptr k from fun z ↦ a (z ▸ hx))]
    exact hx
  refine ⟨e,?_⟩
  intro x hx
  apply in_low (e hx)
  · rw [Board.next_p]; exact fun z ↦ a (z ▸ hx)
  · rw [Board.next_p]; exact fun z ↦ b (z ▸ hx)

omit [NeZero (m-1)] in
theorem stage_pos (h : j+2 ≤ m) : (stage m j).p.val = j+1 := by
  rw [stage,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]

omit [NeZero (m-1)] in
theorem stage_here (h : j+2 ≤ m) : (stage m j).p ∈ (stage m j).X :=
  mem_cols.mpr (by rw [stage_pos h]; omega)

theorem stage_free (h : j+2 < m) : (stage m j).p+1 ∉ (stage m j).X := by
  intro hx
  have v := mem_cols.mp hx
  rw [Fin.val_add,one_val,stage_pos h.le,Nat.mod_eq_of_lt (by omega)] at v
  omega

theorem top_reach (hm : 3 ≤ m) (h : j+2 ≤ m) :
    (tops (fibre (reach m j) (target m))).card = j+2 := by
  have eq : fibre (reach m j) (target m) = flag (stage m j) :=
    funext fun x ↦ propext (visit hm h x)
  rw [eq,top_size]
  exact count_cols h

theorem bottom_reach (hm : 3 ≤ m) (h : j+2 < m) :
    j+2 ≤ (bots (fibre (true :: reach m j) (target m))).card := by
  have ht : Reads ((stage m j).next 0) (true :: reach m j) (target m) :=
    (visit hm h.le).write 0
  have eq : fibre (true :: reach m j) (target m) = flag ((stage m j).next 0) :=
    funext fun x ↦ propext (ht x)
  rw [eq,← low_size]
  have b := card_le_card (low_swap (stage_free h))
  have a : (stage m j).X.card = j+2 := count_cols h.le
  exact a.ge.trans b

#print axioms bottom_reach
end Rings

end Cerny202.Copies
