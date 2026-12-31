/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Relative188

/-!
# A finite exclusion with budgets scaled to the selected late clock
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open Cerny173.Scale Cerny174.Events Cerny177.Short Cerny180.Thin
open scoped Classical
namespace Rates

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {p z : List A} {a b d h k m n H K L U V W J B C R T : ℕ}

def cost (a d K : ℕ) := 1024 * a^2 * d * K^2

theorem bill (vp : 0 < V)
    (one : 8 * cost a d K * (b+L+1) ≤ V)
    (two : 8 * cost a d K * (n*(L+1)) ≤ V) :
    1024*(a:ℝ)^2*d*K*(8*(n:ℝ)/V)*(b+L+1) ≤ n ∧
    1024*(a:ℝ)^2*d*(K:ℝ)^2*(8*(n:ℝ)/V)*(L+1) ≤ 1 := by
  have low : 1024*a^2*d*K ≤ cost a d K :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) K)
  have i := (Nat.mul_le_mul_right (b+L+1) (Nat.mul_le_mul_left 8 low)).trans one
  have x : 8 * (1024*(a:ℝ)^2*d*K) * (b+L+1) ≤ V := by exact_mod_cast i
  have y : 8 * (1024*(a:ℝ)^2*d*(K:ℝ)^2) * (n*(L+1)) ≤ V := by
    unfold cost at two
    exact_mod_cast two
  constructor
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_right x (Nat.cast_nonneg n)]
  field_simp
  linarith only [y]

theorem absorb [Nonempty Q] (sc : TransitiveAction δ) (nq : n = Fintype.card Q)
    (slow : Slow δ a (out δ z).card) (lim : n ≤ 2^(2^h:ℕ))
    (thin : 300*(best δ U-best δ V) ≤ best δ V)
    (ramp : 2^(h+1)*(U+2*n^2) ≤ W+2*n^2)
    (base : n^2 ≤ W) (direct : n*(L+1) ≤ W)
    (cap : 64 * cost a d K * W ≤ V) (late : 2*a*V ≤ n^3)
    (ap : 1 ≤ a) (dp : 1 ≤ d) (kp : 1 ≤ K) (det : Attack δ z L d K) : False := by
  have np : 0 < n := nq.symm ▸ Fintype.card_pos
  have cp : 1 ≤ cost a d K := by unfold cost; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have pay : 64*W ≤ V := by
    have := (Nat.mul_le_mul_right W (Nat.mul_le_mul_left 64 cp)).trans cap
    simpa using this
  have vp : 0 < V := by
    have : 0 < n^2 := by positivity
    omega
  obtain ⟨p,len,guard⟩ := sharpened sc nq lim thin ramp base (by omega)
  have gap := early_rank (w:=p) slow nq np
    ((Nat.mul_le_mul_left (2*a) (show p.length ≤ V by omega)).trans late)
  have small : L+1 ≤ W :=
    (Nat.le_mul_of_pos_left (L+1) np).trans direct
  have one : 8*cost a d K*(p.length+L+1) ≤ V := by
    apply le_trans _ cap
    calc
      _ ≤ 8*cost a d K*(8*W) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have two : 8*cost a d K*(n*(L+1)) ≤ V :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 8 ≤ 64)) direct).trans cap
  obtain ⟨time,fee⟩ := bill vp one two
  rw [nq] at gap guard time fee
  exact exclude ap dp kp Fintype.card_pos (by positivity) guard gap time fee det

#print axioms absorb
end Rates

end Cerny188
