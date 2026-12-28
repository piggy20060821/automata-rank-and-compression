/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Step173

/-!
# Truncated harmonic accounting for jumps in rank
-/

@[expose] public section

noncomputable section

namespace Cerny173

open Finset Cerny104 Cerny105 Cerny110 Cerny114 Cerny171
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {U V P C X Y Z : Finset Q} {W : Finset (Finset Q)} {F : Q → Finset Q}
    {f g : Q → ℝ} {a b c h m q ε θ σ ρ η ξ τ G R : ℝ}
    {x y z : Q} {p u v w : List A}
    {r d n k s t j H L B J K D T N M l i e : ℕ}

/-- Unit cost for excess rank j+1. -/
def tick (B : ℕ) (G : ℝ) (j : ℕ) : ℝ :=
  min (B:ℝ) (G / ((j:ℝ) + 1))

/-- The sum includes each level once, including those skipped in a jump. -/
def bill (B : ℕ) (G : ℝ) (d : ℕ) : ℝ := ∑ j ∈ range d, tick B G j

theorem tick_down (B : ℕ) (hg : 0 ≤ G) : Antitone (tick B G) := by
  intro i j hij
  exact min_le_min le_rfl (div_le_div_of_nonneg_left hg (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hij))

theorem bill_jump (B : ℕ) (hg : 0 ≤ G) (he : e ≤ d) (hd : 0 < d) :
    min (B:ℝ) (G / (d:ℝ)) * ((d-e : ℕ):ℝ) + bill B G e ≤ bill B G d := by
  obtain _|d := d
  · omega
  rw [add_comm]
  have hf : bill B G (d+1) = bill B G e +
      ∑ i ∈ range (d+1-e), tick B G (e+i) := by
    rw [← Nat.add_sub_of_le he]
    unfold bill
    rw [sum_range_add]
    simp
  rw [hf]
  apply add_le_add_right
  rw [mul_comm, ← nsmul_eq_mul, ← card_range (d+1-e), ← sum_const, card_range]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  rw [Nat.cast_add,Nat.cast_one]
  exact tick_down B hg (show e+i ≤ d by omega)

theorem bill_nonneg (B d : ℕ) (hg : 0 ≤ G) : 0 ≤ bill B G d :=
  sum_nonneg fun _ _ ↦ by unfold tick; positivity

theorem bill_mono (B : ℕ) (hg : 0 ≤ G) : Monotone (bill B G) := by
  intro i j hij
  have h := bill_jump (e := i) (d := j) B hg hij
  rcases Nat.eq_zero_or_pos j with e|e
  · obtain rfl : i = j := by omega
    exact le_rfl
  exact le_trans (le_add_of_nonneg_left (by positivity)) (h e)

end Cerny173
