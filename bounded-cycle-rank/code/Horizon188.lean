/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Colours188

/-!
# Every affordable transformation respects one common small bipartite graph
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}

/-- A sample index specifies a real continuation from the late image. -/
def images (δ : A → Q → Q) (X : Finset Q) (W : I → List A) (i : I) : Finset Q :=
  go δ X (W i)

/-- A single assignment of K bits to each point witnesses the whole graph.
Any two points joined by one affordable word differ in every bit. -/
def signed (δ : A → Q → Q) (R : Finset Q) (θ : ℝ) (K M : ℕ) : Prop :=
  ∃ σ : Q → Fin K → Bool, (∀ x ∈ R, (piece R σ x).card ≤ M) ∧
    (∀ x y, edge δ R θ x y → ∀ h, σ x h ≠ σ y h) ∧ paid δ R σ θ

omit [Fintype Q] in
theorem signed.partition (h : signed δ R θ K M) (pos : 0 < K) :
    bipartite δ R θ ∧ ∀ x ∈ R, (component δ R θ x).card ≤ M := by
  obtain ⟨_,small,flip,_⟩ := h
  exact components flip small pos

theorem horizon [Nonempty Q] (sc : TransitiveAction δ) (frame : P = out δ r)
    (late : out δ z ⊆ X) (hard : Events.Hard δ X γ) (ng : 0 ≤ γ)
    (nr : 0 ≤ ρ) (bal : (P.card : ℝ) = ρ * X.card) (l : ℕ)
    (keep : ∀ a : List A, a.length ≤ l * Cerny169.mixingCost (Fintype.card Q) →
      P.card ≤ (go δ P (a++r)).card + e)
    (hp : Law π) (time : ∀ i, (W i).length ≤ B)
    (sub : ∀ i, go δ X (W i) ⊆ P) (small : η ≤ 1)
    (balls : ∀ a : Q × Bool, a.1 ∈ P → (ball P π (images δ X W) η a).card ≤ M)
    (budget : (2 * (Fintype.card Q : ℝ))^2 * (1-η)^K < 1)
    (pos : 0 < K) (nn : 0 ≤ θ) :
    ∃ v : List A, (θ - K * ((ρ+2)*γ)) * v.length ≤ K *
        allowance P X r z (l * Cerny169.mixingCost (Fintype.card Q)) B e ρ γ
          (P.card / (4:ℝ)^l) ∧
      let R := out δ (r++v)
      signed δ R θ K M ∧ bipartite δ R θ ∧
        ∀ x ∈ R, (component δ R θ x).card ≤ M := by
  obtain ⟨_,_,_,_,b⟩ := blend sc frame nr bal l
  obtain ⟨j,separate⟩ := sample hp small budget (images δ X W)
  let U (h : Fin K) := go δ X (W (j h))
  have pay (h : Fin K) (u : List A) :=
    rows b keep hard ng bal late (time (j h)) (sub (j h)) u
  obtain ⟨v,cost,low⟩ := joint nn pay
  rw [Fintype.card_fin] at cost
  refine ⟨v,cost,?_⟩
  rw [out_append,← frame]
  obtain ⟨f,pull,inj⟩ := section_exists δ P v
  have m : signed δ (go δ P v) θ K M := by
    refine ⟨fun x h ↦ bit (U h) (f x),fun x hx ↦ ?_,fun _ _ xy h ↦ ?_,
      pay_section pull low⟩
    · exact restrict_size (I:=I) (π:=π) (U:=images δ X W) (j:=j) separate balls
        (fun y hy ↦ (pull y hy).1) inj hx
    · exact opposite pull low xy h
  exact ⟨m,m.partition pos⟩

#print axioms horizon

end Cerny188.Charts
