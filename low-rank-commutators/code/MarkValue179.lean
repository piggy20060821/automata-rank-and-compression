/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkMenu179

/-!
# The joint objective and its payment for genuine concatenation
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {μ ν : Law A} {σ : ℝ}

def scalar (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (y : Q)
    (σ : ℝ) :=
  (misses δ P μ v y)^2 + huber σ (error δ v (raw δ P μ) y) +
    huber σ (error δ v (held δ P μ) y)

/-- Local objective in units of n times the normalized objective. -/
def value (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (y : Q)
    (σ τ : ℝ) :=
  (Fintype.card Q:ℝ)*scalar δ P μ v y σ +
    costAt δ P μ v y τ excess + costAt δ P μ v y τ lack

def total (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (σ τ : ℝ) :=
  (∑ y ∈ P, value δ P μ v y σ τ) +
    (Fintype.card Q:ℝ)*(mass (held δ P μ)-P.card)

theorem misses_post (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (u v : List A) (y : Q) :
    misses δ P (post μ u) v y = misses δ P μ (u++v) y := by
  simp only [misses,post_eval,List.append_assoc]

theorem scalar_post (δ : A → Q → Q) (P : Finset Q) (h : Generated μ)
    (u v : List A) (sp : 0 < σ) :
    (∑ y ∈ P, scalar δ P (post μ u) v y σ) + mass (held δ P (post μ u)) ≤
      (∑ y ∈ P, scalar δ P μ (u++v) y σ) + mass (held δ P μ) := by
  have b := Cerny178.Physical.down_loss δ P v sp (held_post δ P h u)
  rw [mass_act] at b
  simp only [scalar,misses_post,raw_post,sum_add_distrib,error,act_cat]
  simp only [loss,error] at b
  linarith only [b]

theorem total_post (δ : A → Q → Q) (P : Finset Q) (h : Generated μ)
    (u v : List A) (sp : 0 < σ) (tp : 0 < τ) :
    total δ P (post μ u) v σ τ ≤ total δ P μ (u++v) σ τ := by
  have b := mul_le_mul_of_nonneg_left (scalar_post δ P h u v sp)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card Q))
  have p := sum_le_sum (s:=P) fun y _ ↦ costAt_post δ P h u v y tp excess_nn
  have q := sum_le_sum (s:=P) fun y _ ↦ costAt_post δ P h u v y tp lack_nn
  simp only [total,value,sum_add_distrib,← mul_sum]
  linarith only [b,p,q]

theorem value_nn (δ : A → Q → Q) (P : Finset Q) (h : Generated μ) (v : List A)
    (y : Q) (sp : 0 < σ) (tp : 0 < τ) :
    0 ≤ value δ P μ v y σ τ := by
  have k (φ : ℝ → ℝ) : 0 ≤ costAt δ P μ v y τ φ :=
    sum_nonneg fun x _ ↦ view_nn tp (raw_nn δ P h x) _
  refine add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (k _)) (k _)
  exact add_nonneg (add_nonneg (sq_nonneg _) (huber_pos sp _)) (huber_pos sp _)

#print axioms total_post

end Cerny179.Mark
