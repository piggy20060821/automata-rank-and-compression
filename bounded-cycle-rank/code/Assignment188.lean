/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Tracks188

/-!
# All compatible two-colour assignments have the same rank budget
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}


variable {σ : Q → Fin K → Bool}

/-- Each pair of opposite bit vectors has one member in T, whenever both occur. -/
def compatible (R : Finset Q) (σ : Q → Fin K → Bool) (T : Finset Q) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, (∀ i, σ x i ≠ σ y i) → (x ∈ T ↔ y ∉ T)

omit [Fintype Q] in
theorem legal.inj (h : legal δ σ S w) (sub : S ⊆ R) (ok : compatible R σ X) :
    Set.InjOn (run δ w) (S ∩ X : Finset Q) ∧
    Set.InjOn (run δ w) (S \ X : Finset Q) := by
  constructor
  · intro x hx y hy eq
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨c,d⟩ := mem_inter.mp hy
    by_contra ne
    exact (ok x (sub a) y (sub c) (h x a y c ne eq)).mp b d
  · intro x hx y hy eq
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    obtain ⟨c,d⟩ := mem_sdiff.mp hy
    by_contra ne
    exact b ((ok x (sub a) y (sub c) (h x a y c ne eq)).mpr d)

omit [Fintype Q] in
theorem legal.loss (h : legal δ σ S w) (sub : S ⊆ R) (ok : compatible R σ X)
    (part : X ⊆ R) : lost δ w X + lost δ w (R \ X) ≤ ((R \ S).card : ℝ) := by
  obtain ⟨a,b⟩ := h.inj sub ok
  have u : (S ∩ X).card ≤ (go δ X w).card :=
    (card_image_of_injOn a).symm.le.trans
      (card_le_card (go_mono δ inter_subset_right w))
  have v : (S \ X).card ≤ (go δ (R \ X) w).card :=
    (card_image_of_injOn b).symm.le.trans
      (card_le_card (go_mono δ (fun _ hz ↦ mem_sdiff.mpr
        ⟨sub (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩) w))
  have l : (S.card:ℝ) ≤ (go δ (R \ X) w).card + (go δ X w).card := by
    exact_mod_cast (card_sdiff_add_card_inter S X).symm.le.trans (Nat.add_le_add v u)
  rw [lost,lost,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),
    card_sdiff_of_subset part,Nat.cast_sub (card_le_card part)]
  linarith only [l]

theorem paid.any (ok : paid δ R σ θ) (colour : compatible R σ X)
    (sub : X ⊆ R) (w : List A) : lost δ w X + lost δ w (R \ X) ≤ θ * w.length := by
  obtain ⟨F,_,hyp⟩ := ok.tracks sub
  obtain ⟨a,_,b,_,c⟩ := hyp w
  exact (b.loss a colour sub).trans c

#print axioms paid.any

end Cerny188.Charts
