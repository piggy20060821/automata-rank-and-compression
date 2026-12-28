/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectBarrier155

/-!
# Evolution of independent sets with fixed restored coordinates
-/

@[expose] public section

noncomputable section

namespace Cerny156.Redirect

open Finset Cerny104 Cerny155.Redirect

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V X Y Z : Finset Q} {L h t l j : ℕ} {u v : List A}

/-- An independent subset of the time-t merger graph. -/
def Free (δ : A → Q → Q) (t : ℕ) (X : Finset Q) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Apart δ t x y

/-- The protected set is restored at each cut and all discarded vertices are cleared. -/
def advance (δ : A → Q → Q) (S V X : Finset Q) (a : A) : Finset Q :=
  S ∪ (X.image (δ a) ∩ V)

def carry (δ : A → Q → Q) (S V X : Finset Q) (v : List A) : Finset Q :=
  v.foldl (advance δ S V) X

omit [Fintype Q] in
theorem carry_cat (δ : A → Q → Q) (S V X : Finset Q) (u v : List A) :
    carry δ S V X (u ++ v) = carry δ S V (carry δ S V X u) v := List.foldl_append

omit [Fintype Q] [DecidableEq Q] in
theorem Free.down (f : Free δ t X) (b : l ≤ t) : Free δ l X :=
  fun x hx y hy n ↦ (f x hx y hy n).down b

omit [Fintype Q] [DecidableEq Q] in
theorem Free.subset (f : Free δ t X) (b : Y ⊆ X) : Free δ t Y :=
  fun x hx y hy ↦ f x (b hx) y (b hy)

omit [Fintype Q] [DecidableEq Q] in
theorem Free.injects (f : Free δ t X) (b : v.length ≤ t) : Set.InjOn (run δ v) ↑X :=
  fun _ hx _ hy e ↦ by_contradiction (fun n ↦ f _ hx _ hy n v b e)

/-- A live set is independent, contains all forced positions, and stays in the remnant. -/
structure Live (δ : A → Q → Q) (S V : Finset Q) (t : ℕ) (X : Finset Q) : Prop where
  left : S ⊆ X
  right : X ⊆ V
  free : Free δ t X

omit [Fintype Q] [DecidableEq Q] in
theorem Live.down (f : Live δ S V t X) (b : l ≤ t) : Live δ S V l X :=
  ⟨f.left,f.right,f.free.down b⟩

/-- A live step is an ordinary image if there is no net increase.
The strict inequality in the matching condition is essential here. -/
theorem Live.advance (f : Live δ S V (t+1) X)
    (w : Window δ S L h) (r : Remnant δ S V L)
    (lo : L ≤ t) (hi : t < L+h) (a : A) :
    Live δ S V t (advance δ S V X a) ∧ X.card ≤ (advance δ S V X a).card ∧
      ((advance δ S V X a).card ≤ X.card → advance δ S V X a = X.image (δ a)) := by
  let I := X.image (δ a)
  let U := S ∪ (I ∩ V)
  have iv : U ⊆ V := union_subset r.sub inter_subset_right
  have c : I.card = X.card := card_image_of_injOn (f.free.injects (v:=[a]) (by simp))
  have p : Free δ t I := by
    intro x hx y hy n
    obtain ⟨u,mu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,mv,rfl⟩ := mem_image.mp hy
    exact (f.free _ mu _ mv (fun e ↦ n (congrArg (δ a) e))).next a
  refine ⟨⟨subset_union_left,iv,?_⟩,?_⟩
  · intro x hx y hy n
    rcases mem_union.mp hx with m|z
    · exact (w.guard.separated _ m _ (r.ok _ (iv hy)) n).down (by omega)
    rcases mem_union.mp hy with m|u
    · exact (w.guard.separated _ m _ (r.ok _ (iv hx)) n.symm).symm.down (by omega)
    exact p _ (mem_inter.mp z).1 _ (mem_inter.mp u).1 n
  change X.card ≤ U.card ∧ (U.card ≤ X.card → U = I)
  by_cases good : I ⊆ V
  · have a : I ⊆ U := by
      intro x hx
      exact mem_union_right _ (mem_inter.mpr ⟨hx,good hx⟩)
    exact ⟨c.ge.trans (card_le_card a),fun b ↦ (eq_of_subset_of_card_le a (b.trans c.ge)).symm⟩
  have d : I \ V ⊆ S.biUnion (near δ L) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
    by_contra z
    exact (mem_sdiff.mp hx).2 (r.closed a u (f.right hu) z)
  have missing : (I \ V).biUnion (slotsOf (near δ L) S) ⊆ S \ (I ∩ V) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
    obtain ⟨hxs,e⟩ := mem_filter.mp hxy
    obtain ⟨n,v,hv,g⟩ := mem_near.mp e
    exact mem_sdiff.mpr ⟨hxs,fun z ↦
      p x (mem_inter.mp z).1 y (mem_sdiff.mp hy).1 n v (hv.trans lo) g⟩
  have small := (w.strict _ d (sdiff_nonempty.mpr good)).trans_le (card_le_card missing)
  have e := card_sdiff_add_card_inter I V
  have z := card_sdiff_add_card_inter S (I ∩ V)
  have u := card_union_add_card_inter S (I ∩ V)
  have strict : X.card < U.card := by unfold U;omega
  exact ⟨strict.le,fun b ↦ (strict.not_ge b).elim⟩

#print axioms Live.advance

end Cerny156.Redirect
