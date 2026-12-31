/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectHole155

/-!
# A new edge inside the surviving set at every time

An unchanged induced graph would force every maximum independent
set to keep its cardinality under arbitrary words and contain the same
nonempty set of points. This contradicts transitivity and a reset.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V : Finset Q} {L h t : ℕ}

/-- A survivor set may lose points to the cheaply matched set. -/
structure Remnant (δ : A → Q → Q) (S V : Finset Q) (L : ℕ) : Prop where
  sub : S ⊆ V
  ok : ∀ x ∈ V, x ∉ S.biUnion (near δ L)
  closed : ∀ a x, x ∈ V → δ a x ∉ S.biUnion (near δ L) → δ a x ∈ V

/-- At every step during the window the induced graph itself gains an edge. -/
theorem Window.newEdge (w : Window δ S L h)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ v : List A, ∀ x y, run δ v x = run δ v y)
    (size : 2 ≤ Fintype.card Q) (pos : S.Nonempty)
    (r : Remnant δ S V L) (lo : L ≤ t) (hi : t < L + h) :
    ∃ x ∈ V, ∃ y ∈ V, y ∈ near δ (t+1) x ∧ y ∉ near δ t x := by
  by_contra! no
  let good (Z : Finset Q) := Z ⊆ V ∧ ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → Apart δ t x y
  let F := V.powerset.filter good
  have ins (Z : Finset Q) (g : good Z) : Z ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr g.1,g⟩
  obtain ⟨X,hX,best⟩ := exists_max_image F card
    ⟨∅,ins ∅ ⟨empty_subset _,by simp⟩⟩
  have gx := (mem_filter.mp hX).2
  have add (Z : Finset Q) (g : good Z) : good (S ∪ Z) := by
    refine ⟨union_subset r.sub g.1,?_⟩
    intro x hx y hy n
    rcases mem_union.mp hx with s|z
    · exact (w.guard.separated x s y (r.ok _ (union_subset r.sub g.1 hy)) n).down (by omega)
    rcases mem_union.mp hy with s|a
    · exact (w.guard.separated y s x (r.ok _ (g.1 z)) n.symm).symm.down (by omega)
    exact g.2 x z y a n
  have contains (Z : Finset Q) (g : good Z) (m : Z.card = X.card) : S ⊆ Z := by
    have b := best _ (ins _ (add Z g))
    have e : Z = S ∪ Z := eq_of_subset_of_card_le subset_union_right (b.trans m.ge)
    exact (show S ⊆ S ∪ Z from subset_union_left).trans e.ge
  have step (a : A) (Z : Finset Q) (g : good Z) (m : Z.card = X.card) :
      good (Z.image (δ a)) ∧ (Z.image (δ a)).card = X.card := by
    have ext (x : Q) (hx : x ∈ Z) (y : Q) (hy : y ∈ Z) (n : x ≠ y) :
        Apart δ (t+1) x y := by
      intro v hv e
      have k := no _ (g.1 hx) _ (g.1 hy) (mem_near.mpr ⟨n,v,hv,e⟩)
      obtain ⟨_,u,hu,f⟩ := mem_near.mp k
      exact g.2 x hx y hy n u hu f
    let I := Z.image (δ a)
    have count : I.card = X.card := by
      apply Eq.trans _ m
      apply card_image_of_injOn
      intro x hx y hy e
      by_contra n
      exact ext x hx y hy n [a] (by simp) e
    have safe (x : Q) (hx : x ∈ I) (y : Q) (hy : y ∈ I) (n : x ≠ y) :
        Apart δ t x y := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact (ext _ hu _ hv (fun e ↦ n (congrArg (δ a) e))).next a
    have g' : good (I ∩ V) :=
      ⟨inter_subset_right,fun x hx y hy ↦ safe x (mem_inter.mp hx).1 y (mem_inter.mp hy).1⟩
    have inside : I ⊆ V := by
      by_contra fail
      have d : I \ V ⊆ S.biUnion (near δ L) := by
        intro x hx
        obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
        by_contra z
        exact (mem_sdiff.mp hx).2 (r.closed a u (g.1 hu) z)
      have missing : (I \ V).biUnion (slotsOf (near δ L) S) ⊆ S \ (I ∩ V) := by
        intro x hx
        obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
        obtain ⟨hxs,e⟩ := mem_filter.mp hxy
        obtain ⟨n,v,hv,f⟩ := mem_near.mp e
        exact mem_sdiff.mpr ⟨hxs,fun z ↦
          safe x (mem_inter.mp z).1 y (mem_sdiff.mp hy).1 n v (hv.trans lo) f⟩
      have small := (w.strict _ d (sdiff_nonempty.mpr fail)).trans_le (card_le_card missing)
      have b := best _ (ins _ (add _ g'))
      have e := card_sdiff_add_card_inter I V
      have z := card_sdiff_add_card_inter S (I ∩ V)
      have u := card_union_add_card_inter S (I ∩ V)
      omega
    exact ⟨⟨inside,safe⟩,count⟩
  have all (v : List A) (Z : Finset Q) (g : good Z) (m : Z.card = X.card) :
      S ⊆ Z.image (run δ v) := by
    induction v generalizing Z with
    | nil =>
      intro x hx
      exact mem_image.mpr ⟨x,contains Z g m hx,rfl⟩
    | cons a v ih =>
      obtain ⟨gz,mz⟩ := step a Z g m
      have q := ih _ gz mz
      rw [image_image] at q
      exact q
  obtain ⟨s,hs⟩ := pos
  obtain ⟨v,rv⟩ := reset
  obtain ⟨a,b,n⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card Q)
  have each (y : Q) : y = s := by
    obtain ⟨u,hu⟩ := sc (run δ v s) y
    obtain ⟨x,_,ex⟩ := mem_image.mp (all (v ++ u) X gx rfl hs)
    have app (p : List A) (z : Q) : run δ (p ++ u) z = run δ u (run δ p z) := by
      induction p generalizing z with
      | nil => rfl
      | cons a p ih => exact ih _
    rw [app,rv x s,hu] at ex
    exact ex
  exact n ((each a).trans (each b).symm)

#print axioms Window.newEdge

end Cerny155.Redirect
