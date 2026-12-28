/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mixture177

/-!
# Charging the discounted moves by original letters
-/

@[expose] public section

noncomputable section

namespace Cerny177

open Finset Cerny104 Cerny105 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D : ℝ} {f g : Q → ℝ}

namespace Quiet

theorem time_bound (rl : 0 ≤ ρ) (ru : ρ ≤ 1) (hl : 1 ≤ B*(1-ρ))
    (m : ℕ) : ρ^m*m ≤ B := by
  have h : ρ^m*m*(1-ρ) ≤ 1-ρ^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,Nat.cast_succ]
      have le : ρ^m ≤ 1 := pow_le_one₀ rl ru
      have v : ρ^m*ρ ≤ 1 := (mul_le_of_le_one_right (pow_nonneg rl _) ru).trans le
      linarith only [mul_le_mul_of_nonneg_left ih rl,
        mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr ru)]
  have lt : 0 < 1-ρ := lt_of_le_of_ne (sub_nonneg.mpr ru)
    (fun e ↦ by rw [← e,mul_zero] at hl; linarith)
  exact le_of_mul_le_mul_right ((h.trans (sub_le_self _ (pow_nonneg rl _))).trans hl) lt

theorem cost_one (pay : Pays δ P p τ γ f L)
    (tp : 0 < τ) (gp : 0 ≤ γ) (rl : 0 ≤ ρ) (ru : ρ ≤ 1) (hl : 1 ≤ B*(1-ρ))
    (w u : List A) :
    loss δ P τ (moved δ ρ f u) (w++p) ≤ L + 4*γ*w.length + 4*γ*B := by
  apply (moved_loss δ tp rl ru f P (w++p) u).trans
  have c := pay (u++w)
  rw [List.length_append,List.append_assoc,Nat.cast_add] at c
  have v := mul_le_mul_of_nonneg_left c (pow_nonneg rl u.length)
  have a := mul_le_mul_of_nonneg_left (pay w) (sub_nonneg.mpr (pow_le_one₀ rl ru (n:=u.length)))
  have t := mul_le_mul_of_nonneg_left (time_bound rl ru hl u.length)
    (show 0 ≤ 4*γ by positivity)
  linarith only [v,a,t]

theorem Menu.budget (h : Menu δ ρ f S π) (pay : Pays δ P p τ γ f L)
    (tp : 0 < τ) (gp : 0 ≤ γ) (rl : 0 ≤ ρ) (ru : ρ ≤ 1) (hl : 1 ≤ B*(1-ρ))
    (bp : 0 ≤ B) (w : List A) :
    loss δ P τ f (w++p) +
        (∑ u ∈ S,π u*loss δ P τ (moved δ ρ f u) (w++p)) ≤
      (1+∑ u ∈ S,π u)*(L+4*γ*w.length)+4*γ*B := by
  have t := sum_le_sum (s := S) fun u hu ↦
    mul_le_mul_of_nonneg_left (cost_one pay tp gp rl ru hl w u) (h.nn u hu)
  rw [← sum_mul] at t
  linarith only [pay w,t,mul_le_of_le_one_left (show 0 ≤ 4*γ*B by positivity) h.total]

theorem near (δ : A → Q → Q) (P : Finset Q) (p : List A)
    (gg : 0 ≤ γ) (de : 0 < D) (τ : ℝ) :
    ∃ f, 0 ≤ f ∧ mass f = P.card ∧
      Pays δ P p τ γ f (value δ P p τ γ+D) := by
  obtain ⟨a,o,_⟩ := best δ P p τ gg (ones P)
  have ne : {L | ∃ f, 0 ≤ f ∧ mass f = (P.card:ℝ) ∧ Pays δ P p τ γ f L}.Nonempty :=
    ⟨a,ones P,ones_nonneg P,mass_ones P,o⟩
  obtain ⟨L,⟨f,hf,mf,pf⟩,l⟩ := exists_lt_of_csInf_lt ne
    (show value δ P p τ γ < value δ P p τ γ+D from lt_add_of_pos_right _ de)
  exact ⟨f,hf,mf,fun w ↦ (pf w).trans (add_le_add_left l.le _)⟩

#print axioms Menu.budget

end Quiet

end Cerny177
