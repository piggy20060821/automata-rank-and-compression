/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WindowPick156

/-!
# Deleting labels before growth and protecting the new labels afterwards
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Redirect

open Finset Cerny104 Cerny155.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V W X Y Z : Finset Q} {L h t l j i c : ℕ} {u v : List A} {x : Q}

omit [Fintype Q] in
theorem cost_delete (d : Y ⊆ X)
    (δ : A → Q → Q) (S V Z : Finset Q) (u : List A) :
    (carry δ S V (Z ∪ X) u).card + Y.card ≤
      (carry δ S V (Z ∪ Y) u).card + X.card := by
  have a : Z ∪ X = (Z ∪ Y) ∪ (X \ Y) := by
    rw [union_assoc,union_sdiff_of_subset d]
  have b := (card_le_card (stay_image δ (V \ S) (X \ Y) u)).trans card_image_le
  have e := card_sdiff_add_card_eq_card d
  rw [a,carry_union δ S V (Z ∪ Y)]
  have r := card_union_le (carry δ S V (Z ∪ Y) u) (stay δ (V \ S) (X \ Y) u)
  omega

/-- In the enlarged frame, all conflicts up to the stated horizon
come from the original trajectories. No inserted point is an endpoint. -/
theorem survive (w : Window δ S L h) (r : Remnant δ S V L)
    (enough : v.length + u.length ≤ h)
    (lim : l + v.length + u.length ≤ L+h)
    (d : Y ⊆ interior δ S V v)
    (a : Free δ l (Y.image (run δ u))) :
    Free δ l (carry δ S V (carry δ S V S v ∪ Y) u) := by
  have p := decompose w r (by omega : v.length ≤ h)
  have z := p.travel (v:=u) w r (by omega) (by omega)
  rw [carry_union]
  exact (z.add (stay_mono d δ (V \ S) u)
    (a.subset (stay_image δ (V \ S) Y u)) (by omega)).free

omit [Fintype Q] in
theorem combine_bound (B : Finset Q)
    (fit : Z ⊆ B ∪ X) (f : Free δ l Z)
    (cap : ∀ Y ⊆ X, Free δ l Y → Y.card ≤ i) : Z.card ≤ B.card+i := by
  have h : Z \ B ⊆ X := by
    intro x hx
    obtain ⟨m,b⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (fit m)).resolve_left b
  have a := cap _ h (f.subset sdiff_subset)
  have b := card_sdiff_add_card_inter Z B
  have c := card_le_card (show Z ∩ B ⊆ B from inter_subset_right)
  omega

#print axioms survive

end Redirect

end Cerny156
