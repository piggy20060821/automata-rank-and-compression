/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Choose192
public import Stationary192

/-!
# A stationary physical row and the strict positivity of every chosen origin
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

open Module Light

structure Steady (P : Protocol δ q L I J) (π : I → ℝ) : Prop where
  nn : 0 ≤ π
  total : ∑ i, π i = 1
  invariant : ∀ j, ∑ i, π i * P.T i j = π j
  pos : ∀ i, 0 < π i

variable {P : Protocol δ q L I J} {π : I → ℝ}

theorem Protocol.steady [Nonempty Q] [Nonempty I] (P : Protocol δ q L I J) (hq : 1 ≤ q) :
    ∃ π, Steady P π := by
  have np := Fintype.card_pos (α:=Q)
  have pos : (0:ℝ) < 1/(2*(q:ℝ)^2*Fintype.card Q) := by positivity
  obtain ⟨π,nn,tot,eq⟩ := stationary_exists P.T
    (fun i j ↦ pos.le.trans (P.floorT i j)) P.total
  exact ⟨π,nn,tot,eq,fun i ↦ pos.trans_le (mass_lower P.floorT nn tot eq i)⟩

theorem Steady.test_nn (st : Steady P π) (S : Finset Q) :
    0 ≤ test S (origin P.R π) := by
  rw [eval_test]
  exact sum_nonneg (fun x _ ↦ origin_nn st.nn P.R x)

theorem Steady.miss (st : Steady P π) (zero : test S (origin P.R π) = 0) :
    ∀ x, run δ P.entry x ∉ S := by
  intro x hit
  obtain ⟨i,mem⟩ := P.cover x
  have pos := origin_positive st.pos P.live i mem
  rw [eval_test] at zero
  have b := single_le_sum (f:=origin P.R π) (fun x _ ↦ origin_nn st.nn P.R x) hit
  exact (not_lt.mpr (b.trans zero.le)) pos

theorem Steady.tight (st : Steady P π)
    (low : ∀ w : List A, w.length ≤ L →
      test S (origin P.R π) ≤ test (pre δ w S) (origin P.R π)) (j : J) :
    test (pre δ (P.W j) S) (origin P.R π) = test S (origin P.R π) := by
  by_contra bad
  have strict := sum_lt_sum (s:=(univ : Finset J))
    (fun i _ ↦ mul_le_mul_of_nonneg_left (low _ (P.cost i)) (P.wpos i).le)
    ⟨j,mem_univ j,mul_lt_mul_of_pos_left
      (lt_of_le_of_ne (low _ (P.cost j)) (Ne.symm bad)) (P.wpos j)⟩
  rw [← sum_mul,P.wsum,one_mul,P.invariant st.invariant] at strict
  exact lt_irrefl _ strict

theorem Steady.mean (st : Steady P π) (N : ℕ) (S : Finset Q) :
    ∑ i, π i * ((step P.T)^[N] (freq P.R S)) i = test S (origin P.R π) := by
  induction N with
  | zero => exact (origin_freq ..).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply',average st.invariant]
    exact ih

#print axioms Protocol.steady
#print axioms Steady.tight

end Many

end Cerny192
