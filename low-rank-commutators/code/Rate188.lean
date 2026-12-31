/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Absorb188

/-!
# A quantitative transfer from finite detectors to the length of a true word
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

def ratio (a d K h : ℕ) := 64*cost a d K*(2^(h+1)*3)

theorem speed [Nonempty Q] (sc : TransitiveAction δ) (nq : n = Fintype.card Q)
    (lim : n ≤ 2^(2^h:ℕ)) (hp : 0 < m) (ma : 2*a ≤ 2^m)
    (ap : 1 ≤ a) (dp : 1 ≤ d) (kp : 1 ≤ K) (det : Attack δ z L d K)
    (room : 2*a*((n+L+1)*ratio a d K h^(300*m)) ≤ n^2) :
    ∃ w : List A, (out δ w).card ≤ (out δ z).card ∧ a*w.length < n^3 := by
  by_contra! far
  have slow : Slow δ a (out δ z).card :=
    ⟨⟨z,le_rfl⟩,fun w hw ↦ by rw [←nq]; exact far w hw⟩
  let R := ratio a d K h
  let T := n*(n+L+1)
  have np : 0 < n := nq.symm ▸ Fintype.card_pos
  have rp : 1 ≤ R := by
    unfold R ratio cost
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have late : 2*a*(T*R^(300*m)) ≤ n^3 := by
    calc
      _ = n*(2*a*((n+L+1)*ratio a d K h^(300*m))) := by unfold T R;ring
      _ ≤ n*n^2 := Nat.mul_le_mul_left n room
      _ = _ := by ring
  obtain ⟨U,beginning,finish,thin⟩ := band slow nq np hp ma rp late
  have b : n^2 ≤ U := by
    rw [sq]
    exact (Nat.mul_le_mul_left n (show n ≤ n+L+1 by omega)).trans beginning
  have t : n*(L+1) ≤ U :=
    (Nat.mul_le_mul_left n (show L+1 ≤ n+L+1 by omega)).trans beginning
  let W := 2^(h+1)*3*U
  have uw : U ≤ W := Nat.le_mul_of_pos_left _ (by positivity)
  have ramp : 2^(h+1)*(U+2*n^2) ≤ W+2*n^2 := by
    unfold W
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (show U+2*n^2 ≤ 3*U by omega)).trans (Nat.le_add_right ..)
  have cap : 64 * cost a d K * W ≤ U*R := by
    unfold W R ratio
    exact le_of_eq (by ring)
  exact absorb sc nq slow lim thin ramp (b.trans uw) (t.trans uw) cap finish ap dp kp det

#print axioms speed

end Rates

end Cerny188
