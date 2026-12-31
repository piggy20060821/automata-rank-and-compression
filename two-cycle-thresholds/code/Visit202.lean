/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Enlarge202

/-!
# Realizing every initial segment of column labels by a word
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

namespace Rings
open Cerny104
open scoped Fin.NatCast

/-- List of physical letters realizing l+2 occupied columns on the top row. -/
def reach (m : ℕ) : ℕ → List Bool
  | 0 => true :: ticks m ++ [true]
  | j+1 => true :: (ticks (2*m-1) ++ reach m j)

theorem reach_length (m j : ℕ) (h : 3 ≤ m) : (reach m j).length = m+2+2*m*j := by
  induction j with
  | zero => simp [reach,add_assoc]
  | succ j ih =>
    rw [reach,List.length_cons,List.length_append,len_ticks,ih,Nat.mul_succ]
    omega

variable {m j : ℕ} [NeZero m]

/-- The hole-free column register after l letters of growth. -/
def initCols (m l : ℕ) : Finset (Fin m) := univ.filter (fun x ↦ x.val < l)

omit [NeZero m] in
@[simp] theorem mem_cols {l : ℕ} {x : Fin m} : x ∈ initCols m l ↔ x.val < l := by
  simp [initCols]

omit [NeZero m] in
theorem count_cols {l : ℕ} (le : l ≤ m) : (initCols m l).card = l := by
  have e : (initCols m l).image Fin.val = range l := by
    ext j
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (mem_cols.mp hi)
    intro h
    have j0 := mem_range.mp h
    exact mem_image.mpr ⟨⟨j,j0.trans_le le⟩,mem_cols.mpr j0,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,e,card_range]

def target (m : ℕ) [NeZero m] : Site m := .inl (-1)

def stage (m j : ℕ) [NeZero m] : Board m :=
  ⟨((j+1 : ℕ) : Fin m), initCols m (j+2), False⟩

variable [NeZero (m-1)]

theorem one_ne (m : ℕ) [NeZero m] [NeZero (m-1)] : (1 : Fin m) ≠ 0 :=
  Fin.val_ne_zero_iff.mp (by rw [one_val]; decide)

theorem first_state (m : ℕ) [NeZero m] [NeZero (m-1)] :
    seed (target m) = ⟨1,{0},False⟩ := by
  simp [seed,target,one_ne m]

theorem first_read (hm : 3 ≤ m) :
    Reads (stage m 0) (reach m 0) (target m) := by
  have t : Reads (seed (target m)) [true] (target m) := by
    intro x
    rw [run_cons,run_nil,initial]
  let B : Board m := ⟨1,{0},False⟩
  rw [first_state] at t
  have p : B.ptr m = 1 := by rw [Board.ptr,Fin.natCast_self,sub_zero]
  have r : m % (m-1) = 1 := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have v : B.read m := by
    rw [Board.read,ite_eq_right (by omega),Board.source_eq,r]
    change (1 : Fin m) - 1 ∈ ({0} : Finset (Fin m))
    simp
  have s : B.next m = stage m 0 := by
    have e : initCols m 2 = insert 1 {0} := by
      ext x
      rw [mem_cols,mem_insert,mem_singleton,Fin.ext_iff,Fin.ext_iff,one_val,Fin.val_zero]
      omega
    change _ = Board.mk 1 (initCols m 2) False
    rw [Board.next,p,ite_eq_left v,e]
    simp [B,one_ne m]
  rw [← s]
  exact t.write m

omit [NeZero (m-1)] in
theorem visit_step (hm : 3 ≤ m) (bound : j+3 ≤ m) :
    (stage m j).next (2*m-1) = stage m (j+1) := by
  let B := stage m j
  let i : Fin m := ((j+2 : ℕ) : Fin m)
  have iv : i.val = j+2 := by
    unfold i
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have r : (2*m-1)%(m-1) = 1 := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have up : ((2*m-1 : ℕ) : Fin m) + 1 = 0 := by
    change ((2*m-1 : ℕ) : Fin m) + ((1 : ℕ) : Fin m) = 0
    rw [← Board.castSum,show 2*m-1+1=m+m by omega,Board.castSum,Fin.natCast_self,add_zero]
  have p : B.ptr (2*m-1) = i := by
    have s : B.p+1=i := (Board.castSum (j+1) 1).symm
    rw [Board.ptr,← s]
    apply sub_eq_iff_eq_add.mpr
    rw [add_assoc,add_comm 1,up,add_zero]
  have rd : B.read (2*m-1) := by
    rw [Board.read,ite_eq_right (by omega),Board.source_eq,r]
    change ((j+1 : ℕ) : Fin m) - ((1 : ℕ) : Fin m) ∈ initCols m (j+2)
    rw [Board.castSum,add_sub_cancel_right,mem_cols,Fin.val_natCast]
    have := Nat.mod_le j m
    omega
  have e : insert i B.X = initCols m (j+3) := by
    ext x
    change x ∈ insert i (initCols m (j+2)) ↔ _
    rw [mem_insert,mem_cols,mem_cols,Fin.ext_iff,iv]
    omega
  have no : i ∉ B.X := by
    change i ∉ initCols m (j+2)
    simp [iv]
  change B.next (2*m-1) = Board.mk i (initCols m (j+3)) False
  rw [Board.next,p,ite_eq_left rd,e,propext (iff_false_intro no)]

theorem visit (hm : 3 ≤ m) (bound : j+2 ≤ m) :
    Reads (stage m j) (reach m j) (target m) := by
  induction j with
  | zero => exact first_read hm
  | succ j ih =>
    rw [← visit_step hm bound,reach]
    exact (ih (by omega)).write _

#print axioms visit
end Rings

end Cerny202.Copies
