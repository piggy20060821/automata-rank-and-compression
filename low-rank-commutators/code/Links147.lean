/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Radii110
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pairs that remain cheap after arbitrary short words
-/

@[expose] public section

noncomputable section

namespace Cerny147

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V S D E : Finset Q} {x y z p q : Q} {u v w : List A}
    {n m r t i j k h l d e s a b c L B C H R K T : ℕ}

/-- Each experiment has its own continuation, using the original alphabet. -/
def Safe (δ : A → Q → Q) (L t : ℕ) (x y : Q) :=
  ∀ w : List A, w.length ≤ t → MeetBy δ L (run δ w x) (run δ w y)

omit [DecidableEq Q] in
theorem safe_refl (δ : A → Q → Q) (L t : ℕ) (x : Q) : Safe δ L t x x :=
  fun _ _ ↦ identical ..

omit [DecidableEq Q] in
theorem Safe.rev (h : Safe δ L t x y) : Safe δ L t y x := fun _ c ↦ (h _ c).swap

omit [DecidableEq Q] in
theorem Safe.after (h : Safe δ L t x y) (c : w.length + s ≤ t) :
    Safe δ L s (run δ w x) (run δ w y) := by
  intro v l
  simpa only [run_cat,Function.comp_apply] using
    h (w++v) (by rw [List.length_append]; omega)

/-- An undirected walk with a prescribed number of links. Loops are permitted. -/
inductive Walk (δ : A → Q → Q) (L t : ℕ) (x : Q) : ℕ → Q → Prop
  | zero : Walk δ L t x 0 x
  | add {i : ℕ} {y z : Q} : Walk δ L t x i y → Safe δ L t y z → Walk δ L t x (i+1) z

omit [DecidableEq Q] in
theorem Walk.weaken (a : Walk δ L t x i y) (c : i ≤ j) : Walk δ L t x j y := by
  induction j, c using Nat.le_induction with
  | base => exact a
  | succ _ _ ih => exact ih.add (safe_refl _ _ _ _)

omit [DecidableEq Q] in
theorem Walk.join (a : Walk δ L t x i y) (b : Walk δ L t y j z) :
    Walk δ L t x (i+j) z := by
  induction b with
  | zero => exact a
  | add _ f ih => exact ih.add f

omit [DecidableEq Q] in
theorem Walk.flip (a : Walk δ L t x i y) : Walk δ L t y i x := by
  induction a with
  | zero => exact .zero
  | @add i y z _ f ih =>
    rw [Nat.add_comm]
    exact (Walk.zero.add f.rev).join ih

omit [DecidableEq Q] in
theorem Walk.after (a : Walk δ L t x i y) (c : w.length + s ≤ t) :
    Walk δ L s (run δ w x) i (run δ w y) := by
  induction a with
  | zero => exact .zero
  | add _ f ih => exact ih.add (f.after c)

omit [DecidableEq Q] in
/-- The time bound pays for the tests on the remaining links. -/
theorem Walk.pay (a : Walk δ L t x i y) (time : i*L ≤ t+L) : MeetBy δ (i*L) x y := by
  induction a with
  | zero => exact identical ..
  | @add j y z _ f ih =>
    rw [Nat.succ_mul] at time ⊢
    obtain ⟨w,d,e⟩ := ih (by omega)
    apply MeetBy.before (w:=w) (t:=L) _ (by omega)
    rw [e]
    exact f _ (by omega)

def Same (δ : A → Q → Q) (L t : ℕ) (x y : Q) := ∃ i, Walk δ L t x i y

omit [DecidableEq Q] in
theorem refl (δ : A → Q → Q) (L t : ℕ) (x : Q) : Same δ L t x x := ⟨0,.zero⟩

omit [DecidableEq Q] in
theorem Same.rev (a : Same δ L t x y) : Same δ L t y x := by
  obtain ⟨_,p⟩ := a
  exact ⟨_,p.flip⟩

omit [DecidableEq Q] in
theorem Same.trans (a : Same δ L t x y) (b : Same δ L t y z) : Same δ L t x z := by
  obtain ⟨_,p⟩ := a
  obtain ⟨_,q⟩ := b
  exact ⟨_,p.join q⟩

omit [DecidableEq Q] in
theorem Same.down (a : Same δ L t x y) (cost : s ≤ t) : Same δ L s x y := by
  obtain ⟨_,p⟩ := a
  exact ⟨_,p.after (w:=[]) (by simpa)⟩

#print axioms Walk.pay

end Cerny147
