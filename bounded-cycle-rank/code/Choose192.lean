/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Origin192
public import Light192

/-!
# Picking one physical word below a prescribed average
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

open Light
variable (P : Protocol δ q L I J) {π : I → ℝ}

/-- Evaluating a signed linear functional at the mean over one step. -/
theorem Protocol.linear (W : I → ℝ) (S : Finset Q) :
    (∑ j, P.law j * ∑ i, W i * freq P.R (pre δ (P.W j) S) i) =
    ∑ i, W i * step P.T (freq P.R S) i := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have eq := P.transition S i
  rw [step,← eq,Finset.mul_sum]
  exact sum_congr rfl (fun _ _ ↦ mul_left_comm ..)

theorem Protocol.invariant (stat : ∀ j, ∑ i, π i * P.T i j = π j) (S : Finset Q) :
    (∑ j, P.law j * test (pre δ (P.W j) S) (origin P.R π)) =
    test S (origin P.R π) := by
  simp only [origin_freq]
  rw [P.linear,average stat]

theorem Protocol.choose (W : I → ℝ) (S : Finset Q) :
    ∃ j, (∑ i, W i * freq P.R (pre δ (P.W j) S) i) ≤
      ∑ i, W i * step P.T (freq P.R S) i := by
  have live : (univ : Finset J).Nonempty := by
    by_contra no
    have t := P.wsum
    rw [not_nonempty_iff_eq_empty.mp no,sum_empty] at t
    exact zero_ne_one t
  by_contra! err
  have strict := sum_lt_sum_of_nonempty live (fun j _ ↦
    mul_lt_mul_of_pos_left (err j) (P.wpos j))
  rw [← sum_mul,P.wsum,one_mul,P.linear] at strict
  exact lt_irrefl _ strict

/-- All estimates in one functional can be obtained simultaneously on one
actual prefix. No sampling space for N-tuples is needed. -/
theorem Protocol.choose_iter (N : ℕ) (W : I → ℝ) (S : Finset Q) :
    ∃ u : List A, u.length ≤ N*L ∧
      (∑ i, W i * freq P.R (pre δ u S) i) ≤
      ∑ i, W i * ((step P.T)^[N] (freq P.R S)) i := by
  induction N generalizing W with
  | zero =>
    refine ⟨[],by simp,?_⟩
    have pre0 : pre δ [] S = S := by ext; simp
    rw [pre0,Function.iterate_zero_apply]
  | succ N ih =>
    let D (j : I) := ∑ i, W i * P.T i j
    have trans (x : I → ℝ) : ∑ i, W i * step P.T x i = ∑ j, D j*x j := by
      simp only [step,D,mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    obtain ⟨v,hv,low⟩ := ih D
    obtain ⟨j,hj⟩ := P.choose W (pre δ v S)
    refine ⟨P.W j++v,?_,?_⟩
    · rw [List.length_append,Nat.succ_mul]
      have := P.cost j
      omega
    · rw [pre_cat,Function.iterate_succ_apply',trans]
      rw [trans] at hj
      exact hj.trans low

#print axioms Protocol.choose_iter

end Many

end Cerny192
