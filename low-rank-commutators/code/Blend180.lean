/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Hinge180

/-!
# Uniform mixtures of genuine continuations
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

def blend (μ : Law A) (S : Finset (List A)) : Law A :=
  (S.card:ℝ)⁻¹ • ∑ a ∈ S, post μ a

theorem blend_eq (μ : Law A) (ne : S.Nonempty) (f : List A → ℝ) :
    (S.card:ℝ)*blend μ S f = ∑ a ∈ S, post μ a f := by
  have sp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  simp only [blend,LinearMap.smul_apply,smul_eq_mul,LinearMap.sum_apply,
    mul_inv_cancel_left₀ sp.ne']

theorem blend_prob (h : Prob μ) (ne : S.Nonempty) : Prob (blend μ S) := by
  refine ⟨.scale _ (by positivity) (.sum S _ fun a _ ↦ h.gen.post a),?_⟩
  have sp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  apply mul_left_cancel₀ sp.ne'
  rw [blend_eq _ ne]
  simp only [(h.post _).unit,sum_const,nsmul_eq_mul]

theorem blend_cost (h : Prob μ) (ne : S.Nonempty) (lim : ∀ a ∈ S, a.length ≤ L) :
    cost (blend μ S) ≤ cost μ + L := by
  have sp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  apply le_of_mul_le_mul_left _ sp
  have eq : (S.card:ℝ)*cost (blend μ S) = ∑ a ∈ S, cost (post μ a) := blend_eq _ ne _
  rw [eq,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a ha
  rw [h.cost]
  exact add_le_add_right (Nat.cast_le.mpr (lim a ha)) _

theorem blend_miss (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A)
    (ne : S.Nonempty) (y : Q) :
    (S.card:ℝ)*misses δ P (blend μ S) v y = ∑ a ∈ S, misses δ P (post μ a) v y :=
  blend_eq _ ne _

theorem finish_cost (guard : Hard δ P γ) (ph : P = out δ p) (h : Prob μ)
    (gp : 0 < γ) (lo : 0 ≤ τ) (cp : cost μ ≤ (p.length:ℝ)+1)
    (bn : 0 ≤ B) (ne : S.Nonempty) (lim : ∀ a ∈ S, a.length ≤ L)
    (high : B-γ+4*γ*w.length < hinge δ P (blend μ S) (w++p) τ + 4*γ*cost (blend μ S)) :
    (∑ y ∈ P, misses δ P (blend μ S) (w++p) y) ≤ 12*γ*(p.length+L+1) := by
  have q := blend_prob h ne
  have cap := hinge_upper guard ph q lo w
  have step := blend_cost h ne lim
  linarith only [gp,bn,cap,high,miss_total guard ph q w,
    mul_le_mul_of_nonneg_left cp gp.le,mul_le_mul_of_nonneg_left step gp.le,
    mul_nonneg gp.le (Nat.cast_nonneg (α:=ℝ) L)]

#print axioms finish_cost

end Cerny180.Thin
