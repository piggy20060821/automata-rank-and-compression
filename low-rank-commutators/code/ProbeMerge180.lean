/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ProbePick180
public import AllTap179

/-!
# One fixed list drawn from arbitrary families of terminal-independent probes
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

open Cerny177.Waves

variable {μ : Law A} {i : Q}

/-- A row and a short list of tests witnessing its nonvanishing at any terminal. -/
structure Detector (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (x : Q)
    (L d K : ℕ) where
  row : Q → ℝ
  words : Finset (List A)
  card : words.card ≤ K
  len : ∀ a ∈ words, a.length ≤ L
  witness : ∀ (v : List A) (y : Q), atCut δ v y ⬝ᵥ row ≠ 0 →
    ∃ a ∈ words, held δ P μ x ≤ (d:ℝ)*K*misses δ P (post μ a) v y

/-- Selecting the second basis after all first-stage witness conditions have been fixed
costs at most Kn words even for unbounded alphabets and operation families. -/
theorem combine_detectors (δ : A → Q → Q) (z : List A) (L d K : ℕ)
    (supply : ∀ (P : Finset Q) (μ : Law A), Prob μ → ∀ x : Q, 0 < held δ P μ x →
      ∀ (v : List A) (y : Q), y ∈ out δ v → y ∉ out δ (z++v) →
        ∃ r : Detector δ P μ x L d K, atCut δ v y ⬝ᵥ r.row ≠ 0) :
    Attack δ z L d K := by
  intro P μ h x hx
  let I := Detector δ P μ x L d K
  obtain ⟨U,cap,test⟩ := sublist (fun r : I ↦ r.row)
  let W := U.biUnion (fun r ↦ r.words)
  refine ⟨W,?_,?_,?_⟩
  · have count : (∑ r ∈ U, r.words.card) ≤ ∑ _ ∈ U, K :=
      sum_le_sum fun r _ ↦ r.card
    rw [sum_const,smul_eq_mul,mul_comm] at count
    exact card_biUnion_le.trans (count.trans (Nat.mul_le_mul_left K cap))
  · intro a ha
    obtain ⟨r,_,m⟩ := mem_biUnion.mp ha
    exact r.len a m
  intro v y hit gone
  obtain ⟨r,m,a⟩ := test (atCut δ v y) (supply P μ h x hx v y hit gone)
  obtain ⟨w,n,b⟩ := r.witness v y a
  exact ⟨w,mem_biUnion.mpr ⟨r,m,n⟩,b⟩

#print axioms combine_detectors

end Cerny180.Thin
