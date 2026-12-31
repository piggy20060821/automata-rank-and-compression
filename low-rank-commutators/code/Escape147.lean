/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Packing147

/-!
# Many restricted pairs imply many blocks in a genuine quotient
-/

@[expose] public section

noncomputable section

namespace Cerny147

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V S D E : Finset Q} {x y z p q : Q} {u v w : List A}
    {n m r t i j k h l d e s a b c L B C H R K T : ℕ}

variable [Fintype Q]

/-- Each radius-r ball consumes one vertex and, except in a private class,
at least r more. -/
theorem part_lower (survive : Hard δ X H)
    (time : (r+r)*L ≤ t+L) (cost : (r+r)*L ≤ H) :
    X.card + (X.card - countParts δ L t)*r ≤ Fintype.card Q := by
  classical
  let P := fun x ↦ (disk δ L t x r).card ≤ r
  have p : (X.filter P).card ≤ countParts δ L t := by
    unfold countParts
    rw [← card_univ]
    apply card_le_card_of_injOn (label δ L t) (fun _ _ ↦ mem_univ _)
    intro x m y n e
    have h := shortcut (mem_filter.mp m).2 (label_eq.mp e)
    have d : r*L ≤ (r+r)*L := Nat.mul_le_mul_right L (by omega)
    exact survive (mem_filter.mp m).1 (mem_filter.mp n).1
      ((h.pay (d.trans time)).extend (d.trans cost))
  have sum : (∑ x ∈ X, (disk δ L t x r).card) ≤ Fintype.card Q := by
    rw [← card_biUnion (fun _ mx _ my n ↦ disk_disjoint survive time cost mx my n)]
    exact card_le_univ _
  have h : X.card - countParts δ L t ≤ (X.filter fun x ↦ ¬ P x).card := by
    have := card_filter_add_card_filter_not (s:=X) P
    omega
  have first : (X.filter P).card ≤ ∑ x ∈ X with P x, (disk δ L t x r).card := by
    simpa using sum_le_sum (s:=X.filter P) (f:=fun _ ↦ 1)
      (g:=fun x ↦ (disk δ L t x r).card)
      (fun x _ ↦ card_pos.mpr ⟨x,mem_disk.mpr (Walk.zero.weaken (by omega))⟩)
  have last : (X.filter fun x ↦ ¬ P x).card*(r+1) ≤
      ∑ x ∈ X with ¬P x, (disk δ L t x r).card := by
    simpa using sum_le_sum (s:=X.filter fun x ↦ ¬ P x) (f:=fun _ ↦ r+1)
      (g:=fun x ↦ (disk δ L t x r).card)
      (fun _ m ↦ lt_of_not_ge (mem_filter.mp m).2)
  rw [← sum_filter_add_sum_filter_not X P] at sum
  rw [Nat.mul_succ] at last
  have := Nat.mul_le_mul_right r h
  have := card_filter_add_card_filter_not (s:=X) P
  omega

/-- Every congruence which identifies some pair has at most k classes. -/
def SmallQuotients (δ : A → Q → Q) (k : ℕ) : Prop :=
  ∀ R : Setoid Q, (∀ a : A, ∀ x y, R.r x y → R.r (δ a x) (δ a y)) →
  (∃ x y, x ≠ y ∧ R.r x y) → ∀ Y : Finset Q, (∀ x ∈ Y, ∀ y ∈ Y, R.r x y → x = y) →
    Y.card ≤ k

omit [DecidableEq Q] in
theorem SmallQuotients.bound (q : SmallQuotients δ k) (g : ClosedAt δ L t)
    (diff : x ≠ y) (e : Same δ L t x y) : countParts δ L t ≤ k := by
  classical
  let f : Parts δ L t → Q := Quotient.out
  have h (x : Parts δ L t) : label δ L t (f x) = x := Quotient.out_eq x
  have i : Function.Injective f := Function.LeftInverse.injective h
  have p := q (relation δ L t) (fun a _ _ b ↦ g.letter a b)
    ⟨x,y,diff,e⟩ (univ.image f) (by
      intro x mx y my
      obtain ⟨u,_,rfl⟩ := mem_image.mp mx
      obtain ⟨v,_,rfl⟩ := mem_image.mp my
      intro c
      have a := label_eq.mpr (show Same δ L t (f u) (f v) from c)
      rw [h,h] at a
      exact congrArg f a)
  rw [card_image_of_injective _ i,card_univ] at p
  exact p

theorem escape (q : SmallQuotients δ k) (survive : Hard δ X H)
    (cost : (r+r)*L ≤ H) (many : Fintype.card Q < X.card + (X.card-k)*r)
    (diff : x ≠ y) :
    ∃ w : List A, w.length ≤ (r+r)*L+Fintype.card Q ∧
      ¬ MeetBy δ L (run δ w x) (run δ w y) := by
  by_contra! close
  obtain ⟨t,lo,hi,g⟩ := find_closed δ L ((r+r)*L)
  have h : Safe δ L t x y := fun w l ↦ close w (by omega)
  have e : Same δ L t x y := ⟨1,Walk.zero.add h⟩
  have c := q.bound g diff e
  have a := Nat.mul_le_mul_right r (Nat.sub_le_sub_left c X.card)
  have b := part_lower (t:=t) survive (by omega) cost
  omega

#print axioms escape

end Cerny147
