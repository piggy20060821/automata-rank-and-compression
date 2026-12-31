/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Variation123

/-!
# A simultaneous budget for any weighted list of genuine insertions
-/

@[expose] public section

noncomputable section

namespace Cerny123

open Finset Cerny104 Cerny105

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t : ℝ}

def gain (δ : A → Q → Q) (f : Q → ℝ) (w : List A) :=
  ∑ x ∈ mobile δ w, shade (act δ w f x) * act δ w f x

theorem slope_smul (δ : A → Q → Q) (c : ℝ) (f d : Q → ℝ) (w : List A) (h : ℝ) :
    slope δ c f (h • d) w = h * slope δ c f d w := by
  simp only [slope,map_smul,Pi.smul_apply,smul_eq_mul,mass_smul,mul_sub,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro x _
    ring
  ring

theorem slope_self (δ : A → Q → Q) (c : ℝ) (f : Q → ℝ) (w : List A) :
    slope δ c f f w = 2 * gain δ f w - 2*c*mass f := by
  simp only [slope,gain,mul_sum,mul_assoc]

theorem slope_add (δ : A → Q → Q) (c : ℝ) (f g d : Q → ℝ) (w : List A) :
    slope δ c f (g+d) w = slope δ c f g w + slope δ c f d w := by
  simp only [slope,map_add,Pi.add_apply,mul_add,mass_add,sum_add_distrib]
  ring

theorem slope_sum {I : Type*} (S : Finset I) (H : I → Q → ℝ) (δ : A → Q → Q)
    (c : ℝ) (f : Q → ℝ) (w : List A) :
    slope δ c f (∑ i ∈ S, H i) w = ∑ i ∈ S, slope δ c f (H i) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [slope,mass]
  | @insert i s h ih => rw [sum_insert h,sum_insert h,slope_add,ih]

theorem slope_trial (δ : A → Q → Q) (k c : ℝ) (hf : 0 ≤ f) (w u : List A) :
    waste δ f w u + score δ k c f (u++w) - score δ k c f w - k*u.length ≤
      slope δ c f (act δ u f - f) w := by
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun x ↦ reward (act δ (u++w) f x))
    (mobile_pre δ u w) (fun x _ _ ↦ reward_nn (act_nonneg δ _ hf x))
  rw [act_cat] at a
  simp only [slope,waste,gap,score,map_sub,Pi.sub_apply,act_cat,mass_sub,
    mass_act,List.length_append,Nat.cast_add,sum_sub_distrib,sum_add_distrib]
  linarith

variable {S : Finset (List A)} {p : List A → ℝ}

def adjust (δ : A → Q → Q) (S : Finset (List A)) (p : List A → ℝ) (f : Q → ℝ) (h : ℝ) :=
  h • f + ∑ u ∈ S, p u • (act δ u f - f)

theorem feasible (δ : A → Q → Q) (hf : 0 ≤ f) (hp : ∀ u ∈ S, 0 ≤ p u) (h : ℝ)
    (x : Q) (z : f x = 0) : 0 ≤ adjust δ S p f h x := by
  simp only [adjust,Pi.add_apply,Pi.smul_apply,smul_eq_mul,z,mul_zero,zero_add,
    sum_apply,Pi.sub_apply,sub_zero]
  exact sum_nonneg fun u l ↦ mul_nonneg (hp u l) (act_nonneg δ u hf x)

theorem Peak.test (P : Peak δ k c f t) (k0 : 0 ≤ k) (hp : ∀ u ∈ S, 0 ≤ p u) (h : ℝ) :
    ∃ w, score δ k c f w = t ∧
      (∑ u ∈ S, p u * waste δ f w u) + 2*h*gain δ f w ≤
      k * (∑ u ∈ S, p u * u.length) + 2*h*c*mass f := by
  obtain ⟨w,e,r⟩ := P.reply k0 (feasible δ P.nn hp h)
  refine ⟨w,e,?_⟩
  unfold adjust at r
  rw [slope_add,slope_sum,slope_smul,slope_self] at r
  have one : ∀ u ∈ S, p u * waste δ f w u - k * (p u * u.length) ≤
      slope δ c f (p u • (act δ u f - f)) w := by
    intro u l
    rw [slope_smul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (slope_trial δ k c P.nn w u) (hp _ l))
    rw [e]
    linarith [mul_le_mul_of_nonneg_left (P.low (u++w)) (hp u l)]
  have comb := sum_le_sum one
  rw [sum_sub_distrib,← mul_sum] at comb
  linarith

theorem Peak.scale (P : Peak δ k c f t) (k0 : 0 ≤ k)
    (hp : ∀ u ∈ S, 0 ≤ p u) (h : ℝ) :
    ∃ w, score δ k c f w = t ∧
      (∑ u ∈ S, p u * waste δ f w u) + 2*h*c*mass f ≤
      k * (∑ u ∈ S, p u * u.length) + 2*h*gain δ f w := by
  obtain ⟨w,e,s⟩ := P.test k0 hp (-h)
  exact ⟨w,e,by linarith⟩

#print axioms Peak.scale

end Cerny123
