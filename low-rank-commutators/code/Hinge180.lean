/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Attack180

/-!
# A common terminal for a list chosen after the law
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

variable {μ G : Law A}

def excessAt (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A)
    (τ : ℝ) (y : Q) : ℝ := max 0 (misses δ P μ v y - τ)

def hinge (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A)
    (τ : ℝ) : ℝ := ∑ y ∈ P, excessAt δ P μ v τ y

def Limit (δ : A → Q → Q) (P : Finset Q) (p : List A)
    (γ τ B : ℝ) (μ : Law A) : Prop :=
  ∀ w, hinge δ P μ (w++p) τ + 4*γ*cost μ ≤ B + 4*γ*w.length

theorem miss_total (guard : Hard δ P γ) (ph : P = out δ p) (h : Prob μ) (w : List A) :
    ∑ y ∈ P, misses δ P μ (w++p) y ≤ 2*γ*(cost μ+w.length+p.length) :=
  (sum_le_sum (fun y _ ↦ miss_size δ P h _ y)).trans (size_sum guard ph h w)

theorem hinge_upper (guard : Hard δ P γ) (ph : P = out δ p) (h : Prob μ)
    (t : 0 ≤ τ) (w : List A) :
    hinge δ P μ (w++p) τ ≤ 2*γ*(cost μ+w.length+p.length) :=
  (sum_le_sum (fun y _ ↦ max_le (misses_range δ P h (w++p) y).1
    (sub_le_self _ t))).trans (miss_total guard ph h w)

theorem Limit.cost (h : Limit δ P p γ τ B μ) :
    4*γ*Cerny179.Mark.cost μ ≤ B := by
  have e := h []
  simp only [List.nil_append,List.length_nil,Nat.cast_zero,mul_zero,add_zero] at e
  exact (le_add_of_nonneg_left (show 0 ≤ hinge δ P μ p τ from
    sum_nonneg fun _ _ ↦ le_max_left ..)).trans e

theorem choose (guard : Hard δ P γ) (ph : P = out δ p) (gp : 0 < γ) (t : 0 ≤ τ) :
    ∃ μ B, Prob μ ∧ cost μ ≤ (p.length:ℝ)+1 ∧ 0 ≤ B ∧ Limit δ P p γ τ B μ ∧
      ∀ G : Law A, Prob G →
        ∃ w, B-γ+4*γ*w.length < hinge δ P G (w++p) τ + 4*γ*cost G := by
  let R := {B : ℝ | ∃ μ, Prob μ ∧ Limit δ P p γ τ B μ}
  have start : 2*γ*p.length ∈ R := by
    refine ⟨atom [],prob_atom [],?_⟩
    intro w
    have h := hinge_upper guard ph (prob_atom []) t w
    rw [cost_zero] at h ⊢
    linarith only [h,mul_nonneg gp.le (Nat.cast_nonneg (α:=ℝ) w.length)]
  have ne : R.Nonempty := ⟨_,start⟩
  have low : BddBelow R := by
    refine ⟨0,?_⟩
    rintro B ⟨μ,h,ok⟩
    exact (mul_nonneg (by positivity) h.gen.cost_nn).trans ok.cost
  have lt : sInf R < sInf R + γ := lt_add_of_pos_right _ gp
  obtain ⟨B,⟨μ,h,ok⟩,near⟩ := exists_lt_of_csInf_lt ne lt
  have high := csInf_le low start
  refine ⟨μ,B,h,?_,(mul_nonneg (by positivity) h.gen.cost_nn).trans ok.cost,ok,?_⟩
  · apply le_of_mul_le_mul_left _ gp
    linarith only [ok.cost,near,high,gp,mul_nonneg gp.le (Nat.cast_nonneg (α:=ℝ) p.length)]
  intro G hg
  by_contra! fail
  have mem : B-γ ∈ R := ⟨G,hg,fail⟩
  linarith only [near,csInf_le low mem]

theorem Limit.shift (h : Limit δ P p γ τ B μ) (prob : Prob μ) (w a : List A) :
    hinge δ P (post μ a) (w++p) τ + 4*γ*Cerny179.Mark.cost (post μ a)
      ≤ B+4*γ*w.length+8*γ*a.length := by
  have base := h (a++w)
  simp only [hinge,excessAt,misses,post_eval,List.append_assoc,List.length_append,
    Nat.cast_add,prob.cost] at base ⊢
  linarith only [base]

#print axioms choose
#print axioms Limit.shift

end Cerny180.Thin
