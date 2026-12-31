/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkBudget179

/-!
# Total budget of the joint test on the selected terminal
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

variable {μ η G : Law A} {σ e : ℝ}

theorem total_fee (guard : Hard δ P γ) (ph : P = out δ p)
    (sp : 0 < σ) (tp : 0 < τ) (eq : b = (Fintype.card Q:ℝ)*γ)
    (bp : 0 < b) (lp : 0 < L) (pd : (p.length:ℝ) ≤ d)
    (bound : -(b*d) ≤ B) (pay : Ceiling δ P p σ τ b B μ)
    (h : Frame μ η G s) (bd : Bounded η L 5) (su : s ≤ 1) (reset : s*d = 5*L)
    (hi : B - b*L + 20*b*w.length < total δ P G (w++p) σ τ) :
    ∑ y ∈ P, mixeval μ η s (fun ν ↦ bill δ P G ν (w++p) y σ τ) ≤ 162*b*L := by
  have cap : weightSum η s ≤ 7 := by
    rw [weightSum]
    linarith only [su,bd.amount]
  have base := pay.all h.base.gen sp tp h.gen w (anchor guard ph sp tp eq bp) h.sl
  have q : 10*b*p.length-B ≤ 11*b*d := by
    linarith only [bound,mul_le_mul_of_nonneg_left pd bp.le]
  rw [h.jensen]
  linarith only [base,mul_le_mul_of_nonneg_left q h.sl,
    mul_le_mul_of_nonneg_left bd.clock bp.le,
    mul_lt_mul_of_pos_left hi h.positive,
    mul_le_mul_of_nonneg_right cap (mul_pos bp lp).le,
    congrArg (fun x : ℝ ↦ b*x) reset]

theorem choose_terminal (guard : Hard δ P γ) (ph : P = out δ p)
    (np : 0 < (Fintype.card Q:ℝ)) (gp : 0 < γ) (lp : 0 < L)
    (pd : (p.length:ℝ) ≤ d) (ld : 5*L ≤ d)
    (scale : Scale (Fintype.card Q) σ τ ρ ε e k)
    (ne : S.Nonempty) (lim : ∀ a ∈ S, (a.length:ℝ) ≤ L) :
    ∃ μ η G s w, Prob μ ∧ cost μ ≤ d ∧ cost G ≤ d ∧ (w.length:ℝ) ≤ 2*d+p.length ∧
      Frame μ η G s ∧ Cert δ P μ η S L ρ ∧
      (∑ y ∈ P, mixeval μ η s (fun ν ↦ bill δ P G ν (w++p) y σ τ)) ≤
        162*((Fintype.card Q:ℝ)*γ)*L := by
  have dp : 0 < d := by linarith only [ld,lp]
  have bp := mul_pos np gp
  obtain ⟨μ,B,h,c,bound,pay,choose⟩ :=
    choose_law guard ph scale.sp scale.tp rfl bp dp.le lp
  obtain ⟨η,cert⟩ := certify δ P h np scale.rp lp.le ne lim
  let s := 5*L/d
  have sl : 0 ≤ s := by unfold s; positivity
  have su : s ≤ 1 := (div_le_one dp).mpr ld
  have reset : s*d = 5*L := div_mul_cancel₀ _ dp.ne'
  have F := bary_frame h cert.bounds.gen sl
  have price := F.price cert.bounds c reset
  obtain ⟨w,hi⟩ := choose _ F.prob price
  have t := terminal_time guard ph scale.sp scale.tp rfl bp pd (by linarith only [lp,ld])
    F.prob price bound hi
  exact ⟨μ,η,_,s,w,h,c,price,t,F,cert,
    total_fee guard ph scale.sp scale.tp rfl bp lp pd bound pay F cert.bounds su reset hi⟩

#print axioms choose_terminal

end Cerny179.Mark
