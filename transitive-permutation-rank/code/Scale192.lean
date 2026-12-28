/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Avoid192
public import Pay192
public import LogStep192

/-!
# An explicit finite budget for prefix avoidance
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Many

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The reciprocal saving s and the cost of the analysis in bits. -/
structure Scale (q n t s : ℕ) : Prop where
  qp : 1 ≤ q
  tp : 1 ≤ t
  large : 16*q*(t+1) ≤ s
  size : s^((8*q)^(q+1)) ≤ n
  bits : 2*q^2*n ≤ 2^t

variable {s : ℕ}

theorem Scale.pos (h : Scale q n t s) : 0 < s := by
  have := h.qp
  exact lt_of_lt_of_le (by positivity) h.large

theorem Scale.le (h : Scale q n t s) : s ≤ n := by
  have := h.qp
  exact (Nat.le_self_pow (by positivity) _).trans h.size

theorem Scale.long (h : Scale q n t s) (d : ℕ) (small : d ≤ q)
    (room : (q+1)*(2*t+2) ≤ n) : let D := (q+1)*(2*t+2)
    (D+1)*(n*D+1)^d < 2^D := by
  have := h.qp
  have nn : n ≤ 2^t := (Nat.le_mul_of_pos_left n
    (show 0 < 2*q^2 by positivity)).trans h.bits
  refine lt_of_le_of_lt ?_ (Cerny192.log_large nn room)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) small)

variable {P : Protocol δ q L I J} {π : I → ℝ}

theorem Steady.avoid_short [Nonempty Q] (st : Steady P π)
    (sc : TransitiveAction δ) (h : Scale q (Fintype.card Q) t s)
    (norm : (Fintype.card Q:ℝ)*test F (origin P.R π) ≤ s)
    (light : (out δ z).card * test F (origin P.R π) < 1) :
    ∃ u : List A, s*u.length ≤ 2*Fintype.card Q*L ∧ ∀ x, run δ u x ∉ F := by
  classical
  obtain ⟨B,M,K,H,mp,_,heavy,low,rounds,price,room,time⟩ :=
    Light.pay π st.nn st.total P.count h.qp h.tp h.large h.size h.bits
  have kp : 0 < K := by
    have := h.qp
    have := h.pos
    exact lt_of_lt_of_le (by positivity) price
  obtain ⟨u,fee,miss⟩ := st.avoid sc (st.spread h.qp heavy low rounds)
    (Nat.mul_pos mp h.tp) kp price norm light (h.long _ P.count room)
  refine ⟨u,(Nat.mul_le_mul_left _ fee).trans ?_,miss⟩
  rw [← Nat.mul_assoc s _ L]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_add,Nat.mul_one]
  have := h.le
  omega

#print axioms Steady.avoid_short

end Many

end Cerny192
