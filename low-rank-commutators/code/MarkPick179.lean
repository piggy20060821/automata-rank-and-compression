/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkCert179

/-!
# A near optimum under an exact budget for finite histories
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

variable {μ G η : Law A} {σ : ℝ}

def Ceiling (δ : A → Q → Q) (P : Finset Q) (p : List A)
    (σ τ b B : ℝ) (μ : Law A) : Prop :=
  ∀ w, total δ P μ (w++p) σ τ ≤ B + 20*b*w.length

theorem cost_zero (A : Type*) : cost (atom ([] : List A)) = 0 := by
  simp [cost]

theorem anchor (guard : Hard δ P γ) (ph : P = out δ p)
    (sp : 0 < σ) (tp : 0 < τ) (eq : b = (Fintype.card Q:ℝ)*γ) (bp : 0 < b) :
    Ceiling δ P p σ τ b (10*b*p.length) (atom []) := by
  intro w
  have h := total_upper guard ph (prob_atom []) sp tp w
  rw [cost_zero] at h
  have z := mul_nonneg bp.le (Nat.cast_nonneg (α:=ℝ) w.length)
  rw [eq] at z ⊢
  linarith only [h,z]

theorem choose_law (guard : Hard δ P γ) (ph : P = out δ p)
    (sp : 0 < σ) (tp : 0 < τ) (eq : b = (Fintype.card Q:ℝ)*γ)
    (bp : 0 < b) (dp : 0 ≤ d) (lp : 0 < L) :
    ∃ μ B, Prob μ ∧ cost μ ≤ d ∧ -(b*d) ≤ B ∧ Ceiling δ P p σ τ b B μ ∧
      ∀ G : Law A, Prob G → cost G ≤ d →
        ∃ w, B - b*L + 20*b*w.length < total δ P G (w++p) σ τ := by
  let R := {B : ℝ | ∃ μ, Prob μ ∧ cost μ ≤ d ∧ Ceiling δ P p σ τ b B μ}
  have ne : R.Nonempty := ⟨_,atom [],prob_atom [],by rwa [cost_zero],
    anchor guard ph sp tp eq bp⟩
  have low : ∀ B ∈ R, -(b*d) ≤ B := by
    rintro B ⟨μ,h,price,pay⟩
    have z := total_lower guard h sp tp p
    rw [← eq] at z
    have h₁ := pay []
    simp only [List.nil_append,List.length_nil,Nat.cast_zero,mul_zero,add_zero] at h₁
    linarith only [z,h₁,mul_le_mul_of_nonneg_left price bp.le]
  have lt : sInf R < sInf R + b*L := lt_add_of_pos_right _ (mul_pos bp lp)
  obtain ⟨B,hB,near⟩ := exists_lt_of_csInf_lt ne lt
  have bound := low B hB
  obtain ⟨μ,h,price,pay⟩ := hB
  refine ⟨μ,B,h,price,bound,pay,?_⟩
  intro G hg cg
  by_contra! hi
  have t : B-b*L ∈ R := ⟨G,hg,cg,fun w ↦ hi w⟩
  have q := csInf_le (show BddBelow R from ⟨-(b*d),fun _ m ↦ low _ m⟩) t
  linarith only [q,near]

theorem terminal_time (guard : Hard δ P γ) (ph : P = out δ p)
    (sp : 0 < σ) (tp : 0 < τ) (eq : b = (Fintype.card Q:ℝ)*γ)
    (bp : 0 < b) (pd : (p.length:ℝ) ≤ d) (ld : L ≤ d)
    (h : Prob G) (cg : cost G ≤ d) (bound : -(b*d) ≤ B)
    (hi : B - b*L + 20*b*w.length < total δ P G (w++p) σ τ) :
    (w.length:ℝ) ≤ 2*d+p.length := by
  have upper := total_upper guard ph h sp tp w
  rw [mul_assoc (10:ℝ) (Fintype.card Q:ℝ),← eq] at upper
  apply le_of_mul_le_mul_left _ bp
  linarith only [upper,hi,bound,mul_le_mul_of_nonneg_left ld bp.le,
    mul_le_mul_of_nonneg_left cg bp.le,mul_nonneg bp.le ((Nat.cast_nonneg _).trans pd)]

#print axioms choose_law
#print axioms terminal_time

end Cerny179.Mark
