/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Average166

/-!
# One table and one set working for all short histories
-/

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Pressure
open scoped Classical

variable {m V t k n : ℕ} [NeZero m]
variable {σ τ : Plan m V} {l : List (Step m)} {x y z : Fin m}
    {s : Step m} {A B : Finset (Fin m)} {a b : List (Fin m)}
variable {w : Plan m V → ℕ}

theorem lottery (hv : 0 < V) (hm : m = V*V) (cost : 16 * fee V k t ≤ m)
    (room : 2*(Fintype.card (Step m)+1)^t < 2^k) :
    ∃ (σ : Plan m V) (a : List (Fin m)), a.length = k ∧
      ∀ l : List (Step m), l.length ≤ t → wins V σ l (insert 0 a.toFinset) := by
  by_contra! no
  let I := layers (Step m) t
  let L := layer (Fin m) k
  let C := Fintype.card (Plan m V)
  have yes (a : List (Fin m)) (ha : a ∈ L) (σ : Plan m V) :
      4^k ≤ ∑ l ∈ I, charge V l a σ := by
    have e := layer_mem.mp ha
    obtain ⟨l,hl,f⟩ := no σ a e
    have g := reversible f
    rw [e] at g
    exact g.trans (single_le_sum (f:=fun l ↦ charge V l a σ) (fun _ _ ↦ Nat.zero_le _)
      (layers_mem.mpr hl))
  have b := sum_le_sum (s:=L) (fun a ha ↦ sum_le_sum (s:=univ)
    (fun σ _ ↦ yes a ha σ))
  have e (a : List (Fin m)) : (∑ σ : Plan m V, ∑ l ∈ I, charge V l a σ) =
      (∑ l ∈ I, ∑ σ : Plan m V, charge V l a σ) := sum_comm
  simp_rw [e] at b
  rw [sum_comm (s:=L) (t:=I)] at b
  have h := b.trans (sum_le_sum (s:=I)
    (fun l hl ↦ all_charges hv hm cost (layers_mem.mp hl)))
  have lc : L.card = m^k := by rw [show L = layer (Fin m) k from rfl,layer_size,Fintype.card_fin]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,lc] at h
  have p : 0 < (2*m)^k*C :=
    Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by omega) (NeZero.pos _))) Fintype.card_pos
  have hi : 2*I.card < 2^k :=
    (Nat.mul_le_mul_left 2 (layers_size _ _)).trans_lt room
  have g := Nat.mul_lt_mul_of_pos_right hi p
  have eq : m^k * (C * 4^k) = 2^k * ((2*m)^k*C) := by
    rw [show (4:ℕ) = 2*2 by decide,mul_pow,mul_pow]
    ring
  change m^k * (C * 4^k) ≤ I.card * (2 * ((2*m)^k*C)) at h
  rw [eq,← Nat.mul_assoc I.card,Nat.mul_comm I.card 2] at h
  exact (not_lt.mpr h) g

theorem common_table (hv : 0 < V) (hm : m = V*V) (cost : 16 * fee V k t ≤ m)
    (room : 2*(20*m*m+1)^t < 2^k) :
    ∃ (σ : Plan m V) (Y : Finset (Fin m)), 1 < Y.card ∧ Y.card ≤ k+1 ∧ Good V t σ.val Y := by
  have eq : Fintype.card (Step m) = 20*m*m := by
    unfold Step
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm m (20*m)]
  obtain ⟨σ,a,la,ha⟩ := lottery hv hm cost (by rw [eq];exact room)
  let Y := insert (0 : Fin m) a.toFinset
  refine ⟨σ,Y,?_,(card_insert_le ..).trans (by have := a.toFinset_card_le;omega),?_⟩
  · obtain ⟨x,h,e,_⟩ := ha [] (Nat.zero_le _)
    exact one_lt_card.mpr ⟨x,h,0,mem_insert_self ..,e⟩
  · intro l hl
    obtain ⟨x,h,_,v⟩ := ha l hl
    exact ⟨x,h,v⟩

#print axioms lottery
#print axioms common_table

end Cerny166
