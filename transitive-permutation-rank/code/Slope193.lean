/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import LightCell193

/-!
# The telescoping allowance for ranks above a threshold
-/

@[expose] public section

noncomputable section

namespace Cerny193

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Activity

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t s g d r H M N G B J₀ T₀ : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two Cerny149 Cerny150
variable {I J : Type*} [Fintype I] [Fintype J]

open Cerny192.Many

theorem ShrinkBudget.drop (h : ShrinkBudget δ r s b) (sn : s ≤ Fintype.card Q)
    (p : List A) (gap : r < (out δ p).card)
    (big : Fintype.card Q < s*(out δ p).card) :
    ∃ u : List A, (out δ (u++p)).card < (out δ p).card ∧
      s^3*u.length * (out δ p).card^2 ≤ b*s*(Fintype.card Q)^4 ∧
      s^3*u.length ≤ b*s^2*(Fintype.card Q)^3 := by
  obtain ⟨y,mem,pos,small⟩ := least_count δ p (Nat.zero_lt_of_lt gap)
  have cap : (inv δ {y} p).card ≤ s := by
    rw [Nat.mul_comm s] at big
    exact (Nat.lt_of_mul_lt_mul_left (small.trans_lt big)).le
  have target := (Nat.mul_lt_mul_of_pos_right gap pos).trans_le small
  obtain ⟨u,time,empty⟩ := h.erase _ cap target
  refine ⟨u,cell_lost mem (fun x hx ↦ ?_),?_,?_⟩
  · have hit : x ∈ inv δ (inv δ {y} p) u := Cerny149.mem_inv.mpr hx
    rw [empty] at hit
    exact notMem_empty _ hit
  · apply (Nat.mul_le_mul_right _ time).trans
    calc
      _ = b*(Fintype.card Q)^2*(inv δ {y} p).card *
          ((out δ p).card*(inv δ {y} p).card)^2 := by ring
      _ ≤ b*(Fintype.card Q)^2*s*(Fintype.card Q)^2 := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ cap) (Nat.pow_le_pow_left small 2)
      _ = _ := by ring
  · apply time.trans
    calc
      _ ≤ b*(Fintype.card Q)^2*(s^2*Fintype.card Q) :=
        Nat.mul_le_mul_left _ (by
          rw [show 3=2+1 from rfl,pow_succ]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left cap 2) (cap.trans sn))
      _ = _ := by ring

omit [Fintype Q] [DecidableEq Q] in
theorem pay_step {x y a u : ℕ} (sm : k < m) (pk : 0 < k)
    (fee : u*m^2 ≤ t)
    (ih : x*k+t ≤ (u+y)*k+a*k) :
    x*m+t ≤ y*m+a*m := by
  have delta : u*m*k+t*k ≤ t*m := by
    calc
      _ ≤ u*m*m+t*k := Nat.add_le_add_right (Nat.mul_le_mul_left _ sm.le) _
      _ ≤ t+t*k := Nat.add_le_add_right (by rwa [Nat.mul_assoc,← sq]) _
      _ = t*(k+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ sm
  apply Nat.le_of_mul_le_mul_right _ pk
  have ih' := Nat.mul_le_mul_right m ih
  nlinarith only [delta,ih']

#print axioms ShrinkBudget.drop
#print axioms pay_step

end Activity

end Cerny193
