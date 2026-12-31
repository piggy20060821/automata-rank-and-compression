/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Phase202

/-!
# A prepaid extension inequality with a sharp last move
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

namespace Board
variable {m : ℕ} [NeZero m] (B : Board m) {D : Fin m}

/-- Include one unit for each occupied column to charge the gates themselves. -/
def bill (D : Fin m) :=
  (m-1)*D.val + m*B.support.card + B.phase D + B.support.card

theorem gain_terms {k : ℕ} (D : Fin m)
    (lt : B.support.card < (B.next k).support.card) :
    (B.next k).phase (B.front D k) < m ∧
    (m-1)*(k/(m-1)) < B.phase D + k ∧ 0 < k/(m-1) := by
  refine ⟨(B.next k).phase_lt _ ?_,?_,B.positive lt⟩
  · intro hh
    have e := (B.new_of_growth lt).1
    exact e ((B.mem).mpr (Or.inl hh.1))
  have w := Nat.div_add_mod k (m-1)
  by_cases hz : k % (m-1) = 0
  · have pos := B.phase_pos D (B.swap_growth lt hz)
    omega
  omega

theorem clock (k : ℕ) (h : B.covers D) :
    (m-1)*(B.front D k).val + m*(B.next k).support.card + (B.next k).phase (B.front D k)
      ≤ (m-1)*D.val + m*B.support.card + B.phase D + k := by
  let a := (B.front D k).val - D.val
  have ge := B.front_ge D k
  have eq : D.val+a = (B.front D k).val := by unfold a; omega
  have b := Counter.step (D := D.val) (NeZero.pos m) ((B.next k).phase_le _)
    (B.congruent k a eq)
    (show a ≤ k / (m-1) by have := B.front_le k h; omega)
    (Nat.mul_div_le k (m-1)) (fun _ ↦ B.front_phase k h (by omega))
    (by rintro rfl; exact B.zero_phase h) (B.next_bound k)
    (B.gain_terms D)
  rw [eq] at b
  exact b

theorem payable (k : ℕ) (h : B.covers D) :
    (B.next k).bill (B.front D k) ≤ B.bill D + k + 1 := by
  unfold bill
  have a := B.clock k h
  have b := B.next_bound k
  omega

theorem no_gain {k : ℕ} (h : (B.next k).w ∨ (B.next k).p ∉ (B.next k).X) :
    (B.next k).support.card ≤ B.support.card := by
  by_contra! lt
  obtain ⟨z,r⟩ := B.new_of_growth lt
  rcases h with h|h
  · exact z ((B.mem).mpr (Or.inl h))
  apply h
  rw [next_p,next_bit,ite_eq_left rfl]
  exact r

theorem premium (k : ℕ) (h : B.covers D)
    (last : (B.next k).w ∨ (B.next k).p ∉ (B.next k).X) :
    (B.next k).bill (B.front D k) + 1 ≤ B.bill D + k + 1 := by
  unfold bill
  have a := B.clock k h
  have b := B.no_gain last
  omega

omit [NeZero m] in
theorem width (h : B.covers D) : B.support.card ≤ D.val + 1 := by
  have j : B.support.image Fin.val ⊆ range (D.val+1) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.lt_succ_of_le (h x hx))
  have k := card_le_card j
  rw [card_image_of_injective _ Fin.val_injective,card_range] at k
  exact k

omit [NeZero m] in
theorem cost_floor (h : B.covers D) :
    2*m*B.support.card + B.phase D + 1 ≤ B.bill D + m := by
  have z := B.width h
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.zero_lt_of_lt D.isLt)
  have e := Nat.mul_le_mul_left (m-1) z
  rw [Nat.mul_add,Nat.mul_one] at e
  have p := Nat.succ_mul (m-1) B.support.card
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel hm] at p
  unfold bill
  rw [Nat.mul_assoc]
  omega

#print axioms payable
#print axioms cost_floor
end Board

end Cerny202.Copies
