/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ReachRows192

/-!
# A persistent positive reading bounds the rank of every map
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Game

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b J K l m : ℕ} {q ρ σ ε : ℝ}

open Module Cerny191.Two

/-- Evaluation on a fixed indicator. -/
def test (F : Finset Q) : (Q → ℝ) →ₗ[ℝ] ℝ :=
  ∑ x ∈ F, LinearMap.proj x

def total : (Q → ℝ) →ₗ[ℝ] ℝ := test univ

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem eval_test (F : Finset Q) (f : Q → ℝ) :
    test F f = ∑ x ∈ F, f x := by
  simp only [test,LinearMap.sum_apply,LinearMap.proj_apply]

omit [DecidableEq Q] in
@[simp] theorem eval_total (f : Q → ℝ) : total f = mass f := eval_test _ _

theorem eval_act (δ : A → Q → Q) (F : Finset Q) (u : List A) (f : Q → ℝ) :
    test F (act δ u f) = value δ f u F := by
  rw [eval_test]
  simp only [act_apply,value]
  rw [sum_comm]
  simp

theorem test_extend {X : Set (Q → ℝ)} (bound : Fintype.card Q ≤ finrank ℝ (rows δ X 0)+k)
    (prob : ∀ g ∈ X, mass g = 1)
    (eq : ∀ g ∈ X, ∀ u : List A, u.length ≤ k → test F (act δ u g) = h)
    (mem : f ∈ X) (w : List A) : test F (act δ w f) = h := by
  let d : (Q → ℝ) →ₗ[ℝ] ℝ := test F - h • total
  have sub : rows δ X k ≤ LinearMap.ker d := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g,hg,u,hu,rfl⟩
    change d (act δ u g) = 0
    simp only [d,LinearMap.sub_apply,LinearMap.smul_apply,eq g hg u hu,
      eval_total,mass_act,prob g hg,smul_eq_mul,mul_one,sub_self]
  have e := LinearMap.mem_ker.mp (sub (rows_all bound mem w))
  simpa only [d,LinearMap.sub_apply,LinearMap.smul_apply,eval_total,mass_act,prob f mem,
    smul_eq_mul,mul_one,sub_eq_zero] using e

theorem rank_from_test (sc : TransitiveAction δ) (nn : 0 ≤ f) (prob : mass f = 1)
    (pos : 0 < h) (eq : ∀ w, test F (act δ w f) = h) (z : List A) :
    1 ≤ (out δ z).card*h := by
  obtain ⟨x,hx⟩ : F.Nonempty := by
    by_contra empty
    have t := eq []
    rw [eval_test,not_nonempty_iff_eq_empty.mp empty,sum_empty] at t
    exact pos.ne t
  have cap (y : Q) : act δ z f y ≤ h := by
    obtain ⟨w,r⟩ := sc y x
    rw [← eq (z++w),act_cat,eval_act,value_sum]
    exact single_le_sum (f:=act δ z f) (fun i _ ↦ act_nonneg δ z nn i)
      (mem_filter.mpr ⟨mem_univ y,by rw [r]; exact hx⟩)
  calc
    1 = ∑ y, act δ z f y := (show mass (act δ z f) = 1 by rw [mass_act,prob]).symm
    _ = ∑ y ∈ out δ z, act δ z f y := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ no
      rw [act_apply]
      exact sum_eq_zero fun i hi ↦ ite_eq_right fun e ↦ no (mem_go.mpr ⟨i,hi,e⟩)
    _ ≤ ∑ _y ∈ out δ z, h := sum_le_sum fun i _ ↦ cap i
    _ = _ := by rw [sum_const,nsmul_eq_mul]

#print axioms rank_from_test

end Game

end Cerny192
