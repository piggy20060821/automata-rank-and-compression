/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Assignment188

/-!
# Few input labels lie in fibres with any incompatible pair
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}


variable {σ : Q → Fin K → Bool} {x y : Q}

/-- Include an entire fibre if any two distinct members repeat some bit. -/
def bad (δ : A → Q → Q) (R : Finset Q) (σ : Q → Fin K → Bool) (w : List A) :=
  R.filter fun t ↦ ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ run δ w x = run δ w t ∧
    run δ w y = run δ w t ∧ ∃ i, σ x i = σ y i

omit [Fintype Q] in
theorem legal.bad_outputs (h : legal δ σ S w) :
    go δ (bad δ R σ w) w ⊆ go δ (R \ S) w := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_go.mp hz
  obtain ⟨x,hx,y,hy,ne,a,b,i,e⟩ := (mem_filter.mp ht).2
  by_cases m : x ∈ S
  · have n : y ∉ S := fun l ↦ h x m y l ne (a.trans b.symm) i e
    exact mem_go.mpr ⟨y,mem_sdiff.mpr ⟨hy,n⟩,b⟩
  · exact mem_go.mpr ⟨x,mem_sdiff.mpr ⟨hx,m⟩,a⟩

omit [Fintype Q] in
theorem legal.count (h : legal δ σ S w) (k : 0 < K) :
    S.card ≤ 2 * (go δ S w).card := by
  let X := side S σ true ⟨0,k⟩
  have c : compatible S σ X := by
    intro x hx y hy s
    simp only [X,side,mem_filter,hx,hy,true_and]
    have t := s ⟨0,k⟩
    grind
  obtain ⟨a,b⟩ := h.inj (Subset.refl _) c
  have x : (S ∩ X).card ≤ (go δ S w).card :=
    (card_image_of_injOn a).symm.le.trans (card_le_card (go_mono δ inter_subset_left w))
  have y : (S \ X).card ≤ (go δ S w).card :=
    (card_image_of_injOn b).symm.le.trans (card_le_card (go_mono δ sdiff_subset w))
  rw [two_mul,← card_sdiff_add_card_inter S X]
  exact Nat.add_le_add y x

omit [Fintype Q] in
theorem legal.bad_card (h : legal δ σ S w) (k : 0 < K) :
    (bad δ R σ w).card ≤ 3 * (R \ S).card := by
  let B := bad δ R σ w
  have sub : B ⊆ R := filter_subset ..
  have in_s : legal δ σ (B ∩ S) w := fun x hx y hy ↦
    h x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
  have l : B \ S ⊆ R \ S := fun x hx ↦
    mem_sdiff.mpr ⟨sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have low := card_le_card l
  have high := in_s.count k
  have m : (go δ (B ∩ S) w).card ≤ (R \ S).card := (card_le_card
    ((go_mono δ inter_subset_left _).trans (h.bad_outputs (R:=R)))).trans (go_le ..)
  have t := card_sdiff_add_card_inter B S
  change B.card ≤ _
  omega

theorem paid.bad_card (ok : paid δ R σ θ) (k : 0 < K) (w : List A) :
    ((bad δ R σ w).card : ℝ) ≤ 3 * θ * w.length := by
  obtain ⟨F,_,hyp⟩ := ok.tracks (empty_subset _)
  obtain ⟨_,_,h,_,low⟩ := hyp w
  have b : ((bad δ R σ w).card : ℝ) ≤ 3 * ((R \ F w).card : ℝ) := by
    exact_mod_cast h.bad_card (R:=R) k
  linarith only [b,low]

#print axioms paid.bad_card

end Cerny188.Charts
