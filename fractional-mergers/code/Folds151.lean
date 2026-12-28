/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Lift151

/-!
# Every singular key folds exactly two disjoint pairs with the same test difference
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


structure Folds (δ : A → Q → Q) (S : Finset Q) (a : A)
    (x p y q : Q) : Prop where
  four : Four x p y q
  rect : Rect δ S x p y q
  one : δ a x = δ a y
  two : δ a p = δ a q

theorem Folds.swap (e : Folds δ S a x p y q) : Folds δ S a y q x p :=
  ⟨e.four.swap,e.rect.flip,e.one.symm,e.two.symm⟩

theorem Folds.turn (e : Folds δ S a x p y q) : Folds δ S a p x q y :=
  ⟨e.four.first.last,e.rect.left.right,e.two,e.one⟩

theorem Window.fold (b : Window δ S N T) (e : x ≠ y) (m : δ a x = δ a y) :
    ∃ p q, Folds δ S a x p y q := by
  obtain ⟨i,j,d,l,r⟩ := b.holes e m
  have c : (out δ [a]).card + 2 ≤ Fintype.card Q := by
    have h := card_le_univ (out δ [a] ∪ {i,j})
    have s : Disjoint (out δ [a]) {i,j} := by
      rw [disjoint_left]
      intro z u v
      rcases mem_insert.mp v with rfl|t
      · exact l u
      exact r (mem_singleton.mp t ▸ u)
    rwa [card_union_of_disjoint s,card_insert_of_notMem (by simpa using d),card_singleton] at h
  have ni : ¬ Set.InjOn (δ a) ↑((univ : Finset Q).erase x) := by
    intro h
    have k := card_image_iff.mpr h
    rw [card_erase_of_mem (mem_univ _),card_univ] at k
    have p := card_le_card (image_subset_image (f:=δ a) (erase_subset x univ))
    change _ ≤ (out δ [a]).card at p
    omega
  unfold Set.InjOn at ni
  push Not at ni
  obtain ⟨p,pm,q,qm,t,d⟩ := ni
  have px := (mem_erase.mp pm).1
  have qx := (mem_erase.mp qm).1
  have py : p ≠ y := by
    rintro rfl
    exact (b.no_triple e m (m.trans t)).elim qx d.symm
  have qy : q ≠ y := by
    rintro rfl
    exact (b.no_triple e m (m.trans t.symm)).elim px d
  have four : Four x p y q := ⟨px.symm,e,qx.symm,py,d,qy.symm⟩
  rcases b.parallel e m d t with k|k
  · exact ⟨q,p,⟨qx.symm,e,px.symm,qy,d.symm,py.symm⟩,k,m,t.symm⟩
  exact ⟨p,q,four,k,m,t⟩

omit [Fintype Q] in
theorem erase_same (f : Q → Q) (s : y ∈ R) (d : x ≠ y) (e : f x = f y) :
    (R.erase x).image f = R.image f := by
  apply Subset.antisymm (image_subset_image (erase_subset ..))
  intro t m
  obtain ⟨u,p,rfl⟩ := mem_image.mp m
  by_cases i : u = x
  · subst u
    rw [e]
    exact mem_image_of_mem _ (mem_erase.mpr ⟨d.symm,s⟩)
  exact mem_image_of_mem _ (mem_erase.mpr ⟨i,p⟩)

theorem Folds.inj (k : Folds δ S a x p y q) (b : Loss δ 2) :
    Set.InjOn (δ a) ↑((univ.erase x).erase p) := by
  rw [← card_image_iff]
  apply le_antisymm card_image_le
  rw [erase_same _ (mem_erase.mpr ⟨k.four.xz.symm,mem_univ q⟩) k.four.pz k.two,
    erase_same _ (mem_univ y) k.four.xy k.one,
    card_erase_of_mem (mem_erase.mpr ⟨k.four.xp.symm,mem_univ p⟩),
    card_erase_of_mem (mem_univ x),card_univ]
  have h := b a
  change Fintype.card Q ≤ (univ.image (δ a)).card + 2 at h
  omega

theorem Folds.all (k : Folds δ S a x p y q) (b : Window δ S N T)
    (d : i ≠ j) (e : δ a i = δ a j) :
    (i=x ∧ j=y) ∨ (i=y ∧ j=x) ∨ (i=p ∧ j=q) ∨ (i=q ∧ j=p) := by
  by_cases h : i=x
  · subst i
    exact Or.inl ⟨rfl,(b.no_triple k.four.xy k.one e).resolve_left d.symm⟩
  by_cases l : j=x
  · subst j
    exact Or.inr (Or.inl ⟨(b.no_triple k.four.xy k.one e.symm).resolve_left d,rfl⟩)
  by_cases r : i=p
  · subst i
    exact Or.inr (Or.inr (Or.inl ⟨rfl,(b.no_triple k.four.pz k.two e).resolve_left d.symm⟩))
  by_cases u : j=p
  · subst j
    exact Or.inr (Or.inr (Or.inr ⟨(b.no_triple k.four.pz k.two e.symm).resolve_left d,rfl⟩))
  exact (d (k.inj b.loss (by simp [h,r]) (by simp [l,u]) e)).elim

#print axioms Window.fold
#print axioms Folds.all

end Cerny151
