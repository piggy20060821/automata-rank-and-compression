/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkReference179
public import MarkScreen179
public import MarkScalar179

/-!
# Parameter conditions and the precision of a finite price certificate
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

variable {e σ : ℝ}

structure Scale (n σ τ ρ ε e k : ℝ) : Prop where
  sp : 0 < σ
  tp : 0 < τ
  rp : 0 < ρ
  ep : 0 < e
  kp : 0 < k
  small : e ≤ ε
  range : ε ≤ σ/2
  low : 2*ε ≤ 1
  cap : 8 ≤ n*ρ*τ
  dose : 16*ε ≤ ρ*τ
  ready : 8*ε ≤ ρ^2
  scalar : 8*σ*k ≤ e^2
  ref : k ≤ (ρ^2/8)^2
  affine : 64*(n+1)*τ*k ≤ ρ^3

structure Calm (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A)
    (y : Q) (ε : ℝ) : Prop where
  raw : |error δ v (Mark.raw δ P μ) y| ≤ ε
  held : |error δ v (Mark.held δ P μ) y| ≤ ε
  miss : misses δ P μ v y ≤ ε

structure Steady (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (y : Q)
    (ρ ε e : ℝ) (a : List A) : Prop where
  raw : |error δ v (Mark.raw δ P (post μ a)) y - error δ v (Mark.raw δ P μ) y| ≤ e
  held : |error δ v (Mark.held δ P (post μ a)) y - error δ v (Mark.held δ P μ) y| ≤ e
  miss : misses δ P (post μ a) v y ≤ 2*ρ*(fibre δ v y).card + 2*ε

structure Cert (δ : A → Q → Q) (P : Finset Q) (μ η : Law A) (S : Finset (List A))
    (L ρ : ℝ) : Prop where
  bounds : Bounded η L 5
  screen : ∀ {v : List A} {y : Q} {G : Law A} {σ τ ε e k : ℝ},
    Scale (Fintype.card Q) σ τ ρ ε e k → Generated G →
    Calm δ P μ v y ε → Calm δ P G v y ε →
    bill δ P G μ v y σ τ + η (fun a ↦ bill δ P G (post μ a) v y σ τ) < k →
    ∀ a ∈ S, Steady δ P μ v y ρ ε e a

variable {rows : List A → Q → ℝ} {y : Q} {q : S → ℝ} {B : List A → ℝ}

theorem ScalarPlan.oscillates (h : ScalarPlan δ S f rows q) (sp : 0 < σ) (ep : 0 < ε)
    (small : ε ≤ σ) (cap : 8*σ*k ≤ ε^2)
    (center : |x| ≤ σ/2)
    (one : (Fintype.card Q:ℝ) * rem σ x (error δ v f y) ≤ b)
    (many : ∀ u, (Fintype.card Q:ℝ) * rem σ x (error δ v (rows u) y) ≤ B u)
    (cheap : b + batch q (fun i : S ↦ i.val) B < k) :
    ∀ u ∈ S, |error δ v (rows u) y-error δ v f y| ≤ ε := by
  intro u hu
  by_contra! large
  have low := control (R:=univ) (q:=q) (zeta:=fun i : S ↦ error δ v (rows i.val) y)
    sp center (Nat.cast_nonneg (Fintype.card Q)) ep small (fun i _ ↦ h.nn i) h.tot
    (fun i _ ↦ h.det v y i) ⟨⟨u,hu⟩,mem_univ _,large.le⟩
  have joint := sum_le_sum (s:=univ) fun i _ ↦ mul_le_mul_of_nonneg_left (many i.val) (h.nn i)
  simp only [mul_left_comm (q _) (Fintype.card Q:ℝ),← mul_sum] at joint
  rw [batch_val] at cheap
  linarith only [cap,low,mul_le_mul_of_nonneg_left one sp.le,
    mul_le_mul_of_nonneg_left joint sp.le,mul_lt_mul_of_pos_left cheap sp]


#print axioms ScalarPlan.oscillates

end Cerny179.Mark
