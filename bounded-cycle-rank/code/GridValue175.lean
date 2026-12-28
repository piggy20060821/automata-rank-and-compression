/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GridGap175

/-!
# One physical minimum for all grid scales and every achievable rank
-/

@[expose] public section

noncomputable section

namespace Cerny175.Grid

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P X : Finset Q} {y : Q} {p u v w z : List A} {S : Finset (List A)} {k : ℕ}
    {τ t x b L d γ : ℝ} {f g : Q → ℝ}

open Cerny174.Events

/-- The optimal score over all real nonnegative rows of the prescribed mass. -/
def value (δ : A → Q → Q) (P : Finset Q) (p : List A) (τ γ : ℝ) :=
  sInf {L | ∃ f, 0 ≤ f ∧ mass f = (P.card:ℝ) ∧ Pays δ P p τ γ f L}

theorem value_le (hp : 0 < τ) (pos : 0 ≤ g) (mg : mass g = P.card)
    (a : Pays δ P p τ γ g L) : value δ P p τ γ ≤ L := by
  unfold value
  refine csInf_le ?_ ⟨g,pos,mg,a⟩
  refine bddBelow_def.mpr ⟨0,?_⟩
  rintro b ⟨f,_,_,t⟩
  exact t.pos hp

theorem value_pos (δ : A → Q → Q) (P : Finset Q) (p : List A)
    (hp : 0 < τ) (hg : 0 ≤ γ) : 0 ≤ value δ P p τ γ := by
  obtain ⟨D,a,_⟩ := best δ P p τ hg (ones P)
  unfold value
  refine le_csInf ⟨D,ones P,ones_nonneg P,mass_ones P,a⟩ ?_
  rintro b ⟨f,_,_,t⟩
  exact t.pos hp

omit [Fintype Q] in
theorem hard_anchor (h : Hard δ P γ) (p w : List A) :
    (P.card:ℝ) - (go δ P (w++p)).card ≤ γ*p.length + γ*w.length := by
  have t := h (w++p)
  rw [List.length_append,Nat.cast_add] at t
  linarith

theorem hard_value (h : Hard δ (out δ p) γ) (hp : 0 < τ) (hg : 0 ≤ γ) :
    value δ (out δ p) p τ γ ≤ 2*(γ*p.length) := by
  apply value_le hp (ones_nonneg _) (mass_ones _)
  intro w
  have sub : go δ (out δ p) (w++p) ⊆ out δ p := by
    rw [go_append]; exact go_sub ..
  linarith only [indicator hp sub,hard_anchor h p w,
    mul_nonneg hg (Nat.cast_nonneg (α := ℝ) w.length)]

/-- No connectivity, finiteness of the alphabet, or synchronization assumption.
The witness z has arbitrary price. Select p before τ and k. -/
theorem simultaneous [Nonempty Q] (δ : A → Q → Q) (hg : 0 ≤ γ) :
    ∃ p, (∀ u : List A, ((out δ p).card:ℝ) + γ*p.length ≤ (out δ u).card + γ*u.length) ∧
      ∀ τ : ℝ, 0 < τ →
        let P := out δ p
        let V := value δ P p τ γ
        0 ≤ V ∧ V ≤ 2*(γ*p.length) ∧
        ∀ (k : ℕ), 0 < k → 2*(k:ℝ)*τ ≤ 1 →
        ∀ (g : Q → ℝ), 0 ≤ g → mass g = P.card → OnGrid k g →
        ∀ L, Pays δ P p τ γ g L →
        ∀ z : List A, ((P.card:ℝ)-(out δ z).card)*(τ/4) + 2*V ≤
          (Fintype.card Q:ℝ)*(k*τ)*(L-V) +
            4*(k*τ)*γ*↑((Fintype.card Q).choose 2) + 8*(γ*p.length) := by
  obtain ⟨p,h,cheap⟩ := choose_hard δ hg
  obtain ⟨q⟩ := ‹Nonempty Q›
  have sz : 0 < (out δ p).card := card_pos.mpr ⟨_,run_mem (mem_univ q) δ p⟩
  refine ⟨p,cheap,fun τ hp ↦ ⟨value_pos _ _ _ hp hg,hard_value h hp hg,?_⟩⟩
  intro k hk small g pos mg grid L a z
  exact gap hg hp hk small rfl sz (hard_anchor h p) grid pos mg a
    (fun _ _ u m t ↦ value_le hp u m t) z

#print axioms simultaneous

end Cerny175.Grid
