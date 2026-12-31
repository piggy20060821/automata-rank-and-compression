/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Paired151

/-!
# Three copies of one difference can collapse to at most two distinct outputs
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


/-- The ordered pairs (x,y) and (p,q) represent the same nonzero difference. -/
structure SameDiff (δ : A → Q → Q) (S : Finset Q) (x y p q : Q) : Prop where
  ne : x ≠ y
  rect : Rect δ S x q y p

theorem SameDiff.ne' (e : SameDiff δ S x y p q) (s : Separates δ S T) : p ≠ q :=
  fun i ↦ e.ne (e.rect.left.right.cancel s i.symm)

theorem SameDiff.swap (e : SameDiff δ S x y p q) (s : Separates δ S T) :
    SameDiff δ S p q x y := ⟨e.ne' s,e.rect.flip.left.right⟩

theorem SameDiff.trans (e : SameDiff δ S x y p q) (r : SameDiff δ S x y i j)
    (s : Separates δ S T) : SameDiff δ S p q i j :=
  ⟨e.ne' s,fun f m ↦ by linarith [e.rect f m,r.rect f m]⟩

theorem SameDiff.act (e : SameDiff δ S x y p q)
    (d : run δ w x ≠ run δ w y) :
    SameDiff δ S (run δ w x) (run δ w y) (run δ w p) (run δ w q) :=
  ⟨d,e.rect.act w⟩

theorem SameDiff.together (e : SameDiff δ S x y p q) (s : Separates δ S T)
    (c : run δ w x = run δ w y) : run δ w p = run δ w q :=
  ((e.rect.act w).cancel s c).symm

theorem SameDiff.select (e : SameDiff δ S x y p q)
    (l : Seen δ S T C) (m : x ∈ C) (r : p ∉ C) : y ∈ C ∧ q ∉ C := by
  have a := e.rect _ l.zone
  by_cases u : y ∈ C <;> by_cases z : q ∈ C <;> first | exact ⟨u,z⟩ | norm_num [ones,m,r,u,z] at a

theorem Folds.image (k : Folds δ S a x p y q) (b : Window δ S N T)
    (d : i ≠ j) (e : δ a i = δ a j) :
    δ a i = δ a x ∨ δ a i = δ a p := by
  rcases k.all b d e with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact Or.inl rfl
  · exact Or.inl k.one.symm
  · exact Or.inr rfl
  · exact Or.inr k.two.symm

theorem two_outputs (b : Window δ S N T) (e : SameDiff δ S x y p q)
    (r : SameDiff δ S x y i j) (merge : run δ w x = run δ w y)
    (apart : run δ w x ≠ run δ w p) :
    run δ w i = run δ w x ∨ run δ w i = run δ w p := by
  induction w generalizing x y p q i j with
  | nil => exact (e.ne merge).elim
  | cons a w ih =>
    by_cases d : δ a x = δ a y
    · obtain ⟨t,z,k⟩ := b.fold e.ne d
      have first : δ a p ≠ δ a x :=
        fun h ↦ apart (congrArg (run δ w) h.symm)
      have py : δ a p = δ a q := e.together b.sep (w:=[a]) d
      have same := (k.image b (e.ne' b.sep) py).resolve_left first
      have ij : δ a i = δ a j := r.together b.sep (w:=[a]) d
      rcases k.image b (r.ne' b.sep) ij with h|h
      · exact Or.inl (congrArg (run δ w) h)
      exact Or.inr (congrArg (run δ w) (h.trans same.symm))
    exact ih (e.act (w:=[a]) d) (r.act (w:=[a]) d) merge apart

#print axioms two_outputs

end Cerny151
