/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Carriers202

/-!
# Matching words for the enlargement and reset bounds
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

def finish (m : ℕ) (v : List Bool) := (v ++ ticks (m-1)) ++ [true]

omit [NeZero (m-1)] in
theorem finish_length (v : List Bool) : (finish m v).length = v.length + m := by
  have := NeZero.pos m
  simp only [finish,List.length_append,List.length_cons,List.length_nil,len_ticks]
  omega

theorem finish_fibre (v : List Bool) : toBottom m (finish m v) = fibre v (target m) := by
  have e : ((m-1 : ℕ) : Fin m) = -1 := by
    have h := NeZero.pos m
    apply eq_neg_of_add_eq_zero_left
    change ((m-1 : ℕ) : Fin m) + ((1 : ℕ) : Fin m) = 0
    rw [← Board.castSum,Nat.sub_add_cancel h,Fin.natCast_self]
  change toBottom m ((v ++ ticks (m-1)) ++ true :: ticks 0) = _
  rw [gate_eq]
  ext x
  rw [fibre,fibre,run_cat,Function.comp_apply,end_hit,endpoint,zero_add,e]
  rfl

theorem many_odd (h : j+2 < m) (hm : 3 ≤ m) :
    2*(j+2) ≤ (both (toBottom m (finish m (reach m j)))).card + 1 := by
  have eq : fibre (reach m j) (target m) = flag (stage m j) :=
    funext fun x ↦ propext (visit hm h.le x)
  rw [finish_fibre,both_eq,eq,top_size,← low_size]
  have e : (stage m j).X.card = j+2 := count_cols h.le
  have t := card_le_card (low_off (stage_free h))
  rw [card_erase_of_mem (stage_here h.le)] at t
  omega

omit [NeZero (m-1)] in
theorem even_ptr (hm : m = (j+2)+(j+2)) :
    ((stage m j).ptr (j+3)).val = m-2 := by
  rw [Board.ptr,Fin.val_sub,Fin.val_natCast,Nat.mod_eq_of_lt (show j+3 < m by omega),
    stage_pos (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem many_even (hm : m = (j+2)+(j+2)) :
    m ≤ (both (toBottom m
      (finish m (true :: (ticks (j+3) ++ reach m j))))).card := by
  let B := stage m j
  have p : (B.ptr (j+3)).val = m-2 := even_ptr hm
  have h : j+2 ≤ m := by omega
  have ht := (visit (by omega : 3 ≤ m) h).write (j+3)
  have eq : fibre (true :: (ticks (j+3) ++ reach m j)) (target m) =
      flag (B.next (j+3)) := funext fun x ↦ propext (ht x)
  have a : B.ptr (j+3) ∉ B.X := by
    intro r
    have e := mem_cols.mp r
    omega
  have b : B.ptr (j+3)+1 ∉ B.X := by
    intro r
    have e := mem_cols.mp r
    rw [Fin.val_add,one_val,p,Nat.mod_eq_of_lt (by omega)] at e
    omega
  rw [finish_fibre,both_eq,eq,top_size,← low_size]
  have e : B.X.card = j+2 := count_cols h
  obtain ⟨u,v⟩ := keep_all a b
  have := card_le_card u
  have := card_le_card v
  omega

theorem reset_word (hm : 3 ≤ m) (s : Site m) :
    run (act m) (true :: (ticks 1 ++ reach m (m-2))) s = target m := by
  let B := stage m (m-2)
  have h : m-2+2 = m := Nat.sub_add_cancel (by omega)
  have full : ∀ i, i ∈ B.X :=
    fun i ↦ mem_cols.mpr (by rw [h]; exact i.isLt)
  have rd : B.read 1 := by
    rw [Board.read,ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)]; decide)]
    exact full _
  have all : ∀ i, i ∈ (B.next 1).X := by
    intro i
    rw [Board.next_bit]
    split
    · exact rd
    exact full _
  have spare : (B.next 1).w := full _
  apply ((visit hm h.le).write 1 s).mpr
  change flag (B.next 1) s
  cases s with
  | inl i => exact all _
  | inr i =>
    rw [flag]
    split
    · exact spare
    exact all _

#print axioms many_even
#print axioms many_odd
#print axioms reset_word
end Rings

end Cerny202.Copies
