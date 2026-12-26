/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Survival156

/-!
# An original word lowering many pair prices simultaneously
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Redirect

open Finset Cerny104 Cerny155.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V W X Y Z : Finset Q} {L h t l j i c : ℕ} {u v : List A} {x : Q}

/-- The word is chosen once, before the freely varying subset Y.
No high-horizon independent subfamily can lose fewer than j/2 labels
and still be independent at the lower price after this same word. -/
theorem crossing (w : Window δ S L h) (r : Remnant δ S V L)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ u : List A, ∀ x y, run δ u x = run δ u y)
    (size : 2 ≤ Fintype.card Q) (pos : S.Nonempty)
    {b U gap m j : ℕ} (len : v.length ≤ b) (hi : L + 10*b ≤ U)
    (up : U + b ≤ L+h) (space : m*gap ≤ 3*b)
    (count : Fintype.card Q < m*(j/2+1)) (fuel : j*(Fintype.card Q-1) ≤ b) :
    ∃ l t X, ∃ w : List A, X ⊆ interior δ S V v ∧ Free δ t X ∧
      w.length ≤ 2*b ∧ t+w.length ≤ U ∧ gap+l ≤ t ∧ w.length ≤ t ∧
      ∀ Y ⊆ X, Free δ l (Y.image (run δ w)) → Y.card + j/2 ≤ X.card := by
  obtain ⟨l,t,X,ll,eq,tu,a,f,cap⟩ := choose_band δ (interior δ S V v) (L+5*b) gap count
  have p := decompose w r (by omega : v.length ≤ h)
  have s := p.add a f (by omega)
  let B := carry δ S V S v
  obtain ⟨u,bu,g⟩ := s.many (j:=j) w r sc reset size pos (by omega) (by omega)
  obtain ⟨z,_,_⟩ := s.travel (v:=u) w r (by omega) (by omega)
  obtain ⟨_,more,_⟩ := z.travel (v:=v) w r (by omega) (by omega)
  have len' : (u++v).length ≤ 2*b := by rw [List.length_append];omega
  refine ⟨l,t,X,u++v,a,f,len',by omega,by omega,by omega,?_⟩
  intro Y d e
  have good := survive w r (v:=v) (u:=u++v) (l:=l) (by omega)
    (by omega) (d.trans a) e
  have fit : carry δ S V (B ∪ Y) (u++v) ⊆ B ∪ interior δ S V v := by
    have bsy : B ∪ Y ⊆ B ∪ X := union_subset_union (Subset.refl B) d
    have middle := (carry_mono bsy δ S V u).trans z.right
    have last := carry_mono middle δ S V v
    rw [carry_full δ v r.sub] at last
    rw [carry_cat]
    exact last
  have stop := combine_bound B fit good cap
  have both : (B ∪ X).card = B.card+X.card :=
    card_union_of_disjoint (p.disjoint.mono_right a)
  have gain : (B ∪ X).card+j ≤ (carry δ S V (B ∪ X) (u++v)).card := by
    rw [carry_cat]
    exact g.trans more
  have c := cost_delete d δ S V B (u++v)
  omega

#print axioms crossing

end Redirect

end Cerny156
