/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Blend180

/-!
# Unit error or a paid excess at one disappearing label
-/

@[expose] public section

noncomputable section

namespace Cerny180.Thin

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open Cerny179.Mark
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x b r g₀ a κ s B D E M V γ ε τ ρ : ℝ} {j n l m H k d K L : ℕ}

variable {μ G : Law A} {y : Q}

def spread (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (S : Finset (List A))
    (v : List A) (τ : ℝ) (y : Q) : ℝ :=
  (∑ a ∈ S, excessAt δ P (post μ a) v τ y) -
    (S.card:ℝ)*excessAt δ P (blend μ S) v τ y

theorem spread_nn (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A)
    (ne : S.Nonempty) (τ : ℝ) (y : Q) : 0 ≤ spread δ P μ S v τ y := by
  rw [spread,sub_nonneg,excessAt,mul_max_of_nonneg _ _ (Nat.cast_nonneg _),mul_zero]
  apply max_le (sum_nonneg fun _ _ ↦ le_max_left ..)
  rw [mul_sub,blend_miss _ _ _ _ ne,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  exact sum_le_sum fun _ _ ↦ le_max_right ..

theorem absent (δ : A → Q → Q) (P : Finset Q) (h : Prob μ)
    (miss : y ∉ out δ v) : misses δ P μ v y = 1 := by
  have bad (u : List A) : act δ (u++v) (ones P) y = 0 := by
    rw [act_cat,act_apply]
    exact sum_eq_zero fun i _ ↦ ite_eq_right fun e ↦ miss (mem_go.mpr ⟨i,mem_univ _,e⟩)
  simp only [misses,Cerny179.Mark.bad,error,bad,zero_sub,neg_eq_zero,one_ne_zero,
    ite_false,h.fixed]

theorem charge_one (δ : A → Q → Q) (P : Finset Q) (h : Prob μ) (ne : S.Nonempty)
    (cap : τ ≤ 1) (v : List A) (y : Q)
    (high : y ∈ out δ v → ∃ a ∈ S, 2*τ ≤ misses δ P (post μ a) v y) :
    τ ≤ misses δ P (blend μ S) v y + spread δ P μ S v τ y := by
  have low := spread_nn δ P μ v ne τ y
  by_cases lg : τ ≤ misses δ P (blend μ S) v y
  · exact lg.trans (le_add_of_nonneg_right low)
  have hit : y ∈ out δ v := by
    by_contra miss
    exact lg (cap.trans (absent δ P (blend_prob h ne) miss).ge)
  obtain ⟨a,ha,s⟩ := high hit
  have zero : excessAt δ P (blend μ S) v τ y = 0 :=
    max_eq_left (sub_nonpos.mpr (le_of_not_ge lg))
  rw [spread,zero,mul_zero,sub_zero]
  have t : τ ≤ excessAt δ P (post μ a) v τ y :=
    le_trans (by linarith only [s] :
      τ ≤ misses δ P (post μ a) v y - τ) (le_max_right ..)
  exact t.trans ((single_le_sum (f:=fun u ↦ excessAt δ P (post μ u) v τ y)
    (fun _ _ ↦ le_max_left ..) ha).trans
      (le_add_of_nonneg_left (misses_range δ P (blend_prob h ne) v y).1))

#print axioms charge_one

end Cerny180.Thin
