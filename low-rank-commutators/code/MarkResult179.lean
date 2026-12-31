/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkTotals179

/-!
# Arbitrary prescribed accuracy for common word laws and integer visits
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

variable {σ e T F J N : ℝ} {μ : Law A} {y : Q}

/-- Simultaneous observations at one output after a real terminal v.
The probability bound is pointwise in the inserted word. -/
structure Test (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (y : Q)
    (F B : ℝ) : Prop where
  base : Calm δ P μ v y B
  raw : ∀ a : List A, (a.length:ℝ) ≤ F*Fintype.card Q →
    (Fintype.card Q:ℝ) * (error δ v (Mark.raw δ P (post μ a)) y -
      error δ v (Mark.raw δ P μ) y)^2 ≤ B
  held : ∀ a : List A, (a.length:ℝ) ≤ F*Fintype.card Q →
    (Fintype.card Q:ℝ) * (error δ v (Mark.held δ P (post μ a)) y -
      error δ v (Mark.held δ P μ) y)^2 ≤ B
  integer : ∀ a : List A, (a.length:ℝ) ≤ F*Fintype.card Q →
    misses δ P (post μ a) v y ≤ B

/-- The same history law and terminal are shared by all but Bn outputs of P. -/
def Sample (δ : A → Q → Q) (P : Finset Q) (F B : ℝ) : Prop :=
  ∃ (μ : Law A) (v : List A) (E : Finset Q), Prob μ ∧ cost μ + v.length ≤
    B*(Fintype.card Q:ℝ)^3 ∧ E ⊆ P ∧ (E.card:ℝ) ≤ B*Fintype.card Q ∧
    ∀ y ∈ P, y ∉ E → Test δ P μ v y F B

theorem Setup.test (h : Setup M F B T σ τ ρ ε) (bp : 0 < B)
    (np : 0 < (Fintype.card Q:ℝ)) (calm : Calm δ P μ v y ε)
    (keep : (fibre δ v y).card ≤ (2:ℝ)/B)
    (reads : ∀ a : List A, (a.length:ℝ) ≤ F*Fintype.card Q →
      Steady δ P μ v y ρ ε (Real.sqrt (B/Fintype.card Q)) a) : Test δ P μ v y F B := by
  have low : ε ≤ B := by linarith only [h.ep,h.eps]
  have small {x : ℝ} (t : |x| ≤ Real.sqrt (B/Fintype.card Q)) :
      (Fintype.card Q:ℝ)*x^2 ≤ B := by
    have le := pow_le_pow_left₀ (abs_nonneg x) t 2
    rw [sq_abs,Real.sq_sqrt (div_nonneg bp.le np.le),le_div_iff₀ np] at le
    rwa [mul_comm]
  exact ⟨⟨calm.raw.trans low,calm.held.trans low,calm.miss.trans low⟩,
    fun a ha ↦ small (reads a ha).raw,fun a ha ↦ small (reads a ha).held,
    fun a ha ↦ (reads a ha).miss.trans (h.narrow bp keep)⟩

theorem sample_at (z : Setup M F B T σ τ ρ ε) (r : Threshold M F B T τ ρ ε J)
    (mp : 0 < M) (fp : 0 < F) (bp : 0 < B)
    (nj : J ≤ (Fintype.card Q:ℝ)) (time : J*p.length ≤ (Fintype.card Q:ℝ)^3)
    (guard : Hard δ (out δ p) (M/(Fintype.card Q:ℝ)^2)) :
    Sample δ (out δ p) F B := by
  let P := out δ p
  let N := (Fintype.card Q:ℝ)
  let d := (p.length:ℝ)+N^2
  have np : 0 < N := zero_lt_one.trans_le (r.unit.trans nj)
  have pd : (p.length:ℝ) ≤ d := le_add_of_nonneg_right (sq_nonneg _)
  have dp : 0 ≤ d := (Nat.cast_nonneg p.length).trans pd
  have scale := Setting z r bp nj
  obtain ⟨price,ld⟩ := r.cost nj time (Nat.cast_nonneg _)
  obtain ⟨μ,w,E,h,c,t,sub,bound,ok⟩ := visits guard rfl np (div_pos mp (pow_pos np _))
    (mul_pos fp np) pd ld scale
  have half : (E.card:ℝ) ≤ B*N/2 :=
    le_of_mul_le_mul_right (bound.trans (r.expense z bp np dp price)) (mul_pos z.ep scale.kp)
  let W := P.filter (fun y ↦ (2:ℝ)/B < (fibre δ (w++p) y).card)
  have lw : (W.card:ℝ) ≤ B*N/2 := few_wide δ _ P bp
  refine ⟨μ,w++p,E ∪ W,h,?_,union_subset sub (filter_subset ..),?_,?_⟩
  · rw [List.length_append,Nat.cast_add]
    exact r.clock np price pd t c
  · have l : ((E ∪ W).card:ℝ) ≤ E.card + (W.card:ℝ) := by
      exact_mod_cast card_union_le E W
    change ((E ∪ W).card:ℝ) ≤ B*N
    linarith only [l,lw,half]
  intro y m o
  have ne : y ∉ E := fun q ↦ o (mem_union_left _ q)
  have small : (fibre δ (w++p) y).card ≤ (2:ℝ)/B :=
    le_of_not_gt fun q ↦ o (mem_union_right _ (mem_filter.mpr ⟨m,q⟩))
  exact z.test bp np (ok y m ne).1 small (ok y m ne).2

/-- No transitivity is needed once the protected prefix is supplied. -/
theorem sample (mp : 0 < M) (fp : 0 < F) (bp : 0 < B) :
    ∃ j : ℕ, ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
      {δ : A → Q → Q} {p : List A}, j ≤ Fintype.card Q → j*p.length ≤ (Fintype.card Q)^3 →
      Hard δ (out δ p) (M/(Fintype.card Q:ℝ)^2) → Sample δ (out δ p) F B := by
  obtain ⟨T,σ,τ,ρ,ε,z⟩ := setup mp fp bp
  obtain ⟨j,r⟩ := z.threshold bp
  refine ⟨j,?_⟩
  intro Q A i e δ p nj time guard
  exact sample_at z r mp fp bp (Nat.cast_le.mpr nj) (by exact_mod_cast time) guard

#print axioms sample

end Cerny179.Mark
