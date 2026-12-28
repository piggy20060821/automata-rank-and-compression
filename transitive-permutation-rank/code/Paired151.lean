/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Residual151

/-!
# The two folds persist together on every affordable full image
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


theorem patch_step (b : Window δ S N T) (l : Lifts δ S w) (c : Patch δ S w)
    (act : Paired δ S (w++[a])) : Patch δ S (w++[a]) := by
  intro g m f p e
  obtain ⟨h,r,u⟩ := c m (f ∘ δ a) p (fun x k ↦ by
    rw [e x k,run_cat]
    rfl)
  let x := run δ w p
  have mx : x ∈ out δ w := in_range.mpr ⟨_,rfl⟩
  have eq (i : Q) : h (run δ w i) = g i := congrFun r i
  by_cases hit : ∃ y ∈ out δ w, x ≠ y ∧ δ a x = δ a y
  · obtain ⟨y,hy,d,k⟩ := hit
    obtain ⟨q,t,fold⟩ := b.fold d k
    obtain ⟨H,e',t'⟩ := l (f:=h) (by rwa [r])
    have mq := act rfl fold mx hy
    have mt := act rfl fold.swap hy mx
    have a₀ := fold.rect _ e'
    rw [t' _ mx,t' _ mq,t' _ hy,t' _ mt,u q fold.four.xp.symm,
      u y d.symm,u t fold.four.xz.symm,Function.comp_apply,Function.comp_apply,
      Function.comp_apply,fold.two] at a₀
    have all (i : Q) : h i = f (δ a i) := by
      by_cases j : i = x
      · rw [j,k]; exact add_right_cancel a₀
      exact u _ j
    refine ⟨f,?_,fun _ _ ↦ rfl⟩
    funext i
    rw [run_cat,Function.comp_apply,Function.comp_apply,← eq i,all]
    rfl
  push Not at hit
  let h' (y : Q) := if y = δ a x then h x else f y
  refine ⟨h',?_,?_⟩
  · funext i
    rw [run_cat,Function.comp_apply,Function.comp_apply,← eq i]
    change h' (δ a (run δ w i)) = _
    by_cases r : run δ w i = x
    · simp [r,h']
    have d := (hit _ (in_range.mpr ⟨i,rfl⟩) (Ne.symm r)).symm
    rw [u _ r]
    simp [h',d]
  · intro y d
    rw [run_cat,Function.comp_apply] at d
    exact ite_eq_right d

structure Whole (δ : A → Q → Q) (S : Finset Q) (w : List A) : Prop where
  lift : Lifts δ S w
  patch : Patch δ S w
  both : Paired δ S w

theorem Window.whole (b : Window δ S N T) (w : List A) (l : w.length ≤ N) :
    Whole δ S w := by
  have ih (u : List A) (d : u.length < w.length) := b.whole u (d.le.trans l)
  have lift : Lifts δ S w := by
    cases w with
    | nil =>
      intro f h
      exact ⟨f,h,fun _ _ ↦ rfl⟩
    | cons a w =>
      have hr := ih w (by simp)
      exact hr.lift.prepend b hr.patch _
  have paired : Paired δ S w := by
    rintro u a rfl x p y q k m n
    cases u with
    | nil => simp [out]
    | cons i u =>
      have h := ih u (by simp)
      have f := ih (u++[a]) (by simp)
      exact paired_step b (by simp only [List.length_append,List.length_cons] at *;omega)
        h.lift h.patch f.both i k m n
  refine ⟨lift,?_,paired⟩
  cases w using List.reverseRecOn with
  | nil =>
    intro g _ f p h
    exact ⟨g,rfl,fun i l ↦ h i l⟩
  | append_singleton w a =>
    have u := ih w (by simp)
    exact patch_step b u.lift u.patch paired
termination_by w.length

#print axioms Window.whole

end Cerny151
