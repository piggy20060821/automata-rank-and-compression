/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Trim188

/-!
# A coherent family of marked subsets at every word with their exact cost
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}


variable {φ : Q → ℕ} {x y : Q} {σ : Q → Fin K → Bool}

theorem trim_card (h : Function.Injective φ) (δ : A → Q → Q)
    (R : Finset Q) (σ : Q → Fin K → Bool) (w : List A) :
    ((R \ trim δ R σ φ w).card : ℝ) ≤ bill δ (side R σ true) (side R σ false) w := by
  let G (i : Fin K) (b : Bool) := dropped δ (side R σ b i) φ w
  have sub : R \ trim δ R σ φ w ⊆ univ.biUnion (fun i ↦ G i true ∪ G i false) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    have n : ¬∀ y ∈ R, run δ w y = run δ w x → ∀ i, σ y i = σ x i → φ x ≤ φ y :=
      fun r ↦ b (mem_filter.mpr ⟨a,r⟩)
    push Not at n
    obtain ⟨y,hy,eq,i,e,lt⟩ := n
    have d : x ∈ G i (σ x i) :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,rfl⟩,fun k ↦
        (not_le.mpr lt) ((mem_filter.mp k).2 _ (mem_filter.mpr ⟨hy,e⟩) eq)⟩
    refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
    cases c : σ x i <;> rw [c] at d
    · exact mem_union_right _ d
    exact mem_union_left _ d
  have c : (R \ trim δ R σ φ w).card ≤ ∑ i, ((G i true).card + (G i false).card) :=
    (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_sum fun _ _ ↦ card_union_le ..))
  have e := (Nat.cast_le.mpr c :
    ((R \ trim δ R σ φ w).card : ℝ) ≤ (↑(∑ i, ((G i true).card + (G i false).card)) : ℝ))
  simpa only [Nat.cast_sum,Nat.cast_add,G,dropped_card δ _ h,bill] using e

/-- Mark Y before choosing any word. Whenever Y itself is legal it is included. -/
theorem paid.tracks (ok : paid δ R σ θ) (sub : Y ⊆ R) :
    ∃ F : List A → Finset Q, (∀ u v, F (u++v) ⊆ F u) ∧
      ∀ w : List A, F w ⊆ R ∧ (legal δ σ Y w → Y ⊆ F w) ∧
        legal δ σ (F w) w ∧ go δ (F w) w = go δ R w ∧
        ((R \ F w).card : ℝ) ≤ θ * w.length := by
  obtain ⟨φ,h,pref⟩ := priority Y
  exact ⟨trim δ R σ φ, trim_prefix δ R σ φ, fun w ↦
    ⟨trim_sub ..,fun yes ↦ trim_marked sub yes pref,trim_legal δ R σ h w,
      trim_covers ..,(trim_card h δ R σ w).trans (ok w)⟩⟩

#print axioms trim_card
#print axioms paid.tracks

end Cerny188.Charts
