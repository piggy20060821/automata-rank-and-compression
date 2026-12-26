/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Thin116

/-!
# Actual schedules for avoiding whole sets via rank gaps
-/

@[expose] public section

noncomputable section

namespace Cerny116

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {P D : Finset Q} {z₀ : List A} {p : ℕ → ℕ} {a c : ℕ}

theorem open_room (P : Prices δ z₀ p) (gap : p i + t < p (i+1))
    (enough : b+i < Fintype.card Q) : Room δ b t (p i) := by
  obtain ⟨w,c,_,size⟩ := P.stop (i:=i) (by omega)
  refine ⟨w,c.le,by omega,hard_iff.mpr ?_⟩
  intro v d
  apply (go_le ..).antisymm
  by_contra! loss
  have h := P.upgrade (v:=w++v) (L:=t) c size (by rwa [out_append])
    (by rw [List.length_append]; omega)
  omega

/-- The first index counts allowed remaining points of the target,
the second is the already spent length, the third the final budget. -/
inductive Schedule (δ : A → Q → Q) [Fintype Q] [DecidableEq Q] : ℕ → ℕ → ℕ → Prop
  | done {l L : ℕ} (d : l ≤ L) : Schedule δ 0 l L
  | next {k l L c : ℕ}
    (pay : Room δ (k+1) (Fintype.card Q - (k+1) + l) c)
    (rest : Schedule δ k (l + c + (Fintype.card Q - (k+1))) L) : Schedule δ (k+1) l L

theorem Schedule.finish (M : AllTargets δ) (plan : Schedule δ k l L)
    (short : v.length ≤ l) (size : (out δ v ∩ S).card ≤ k) :
    ∃ y : List A, y.length ≤ L ∧ Disjoint (out δ y) S := by
  induction plan generalizing v with
  | done d => exact ⟨v,short.trans d,disjoint_iff_inter_eq_empty.mpr
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero size))⟩
  | next pay _ ih =>
    obtain ⟨y,c,h⟩ := pay.step M size short le_rfl
    exact ih c h

def Exclude (δ : A → Q → Q) (k L : ℕ) : Prop :=
  ∀ S : Finset Q, S.card ≤ k → ∃ y : List A, y.length ≤ L ∧ Disjoint (out δ y) S

theorem Schedule.exclude (M : AllTargets δ) (plan : Schedule δ k 0 L) :
    Exclude δ k L :=
  fun _ h ↦ plan.finish (v:=[]) M le_rfl ((card_le_card inter_subset_right).trans h)

theorem Exclude.mono (h : Exclude δ k L) (size : j ≤ k) (time : L ≤ l) :
    Exclude δ j l := by
  intro S c
  obtain ⟨u,d,a⟩ := h S (c.trans size)
  exact ⟨u,d.trans time,a⟩

/-- Surplus in S is removed one point at a time; the next image may use
a completely different word and may be mapped outside S. -/
theorem Exclude.raise (M : AllTargets δ) (earlier : Exclude δ k l)
    (pay : Room δ 1 (Fintype.card Q + l) c) :
    Exclude δ (k+1) (c + Fintype.card Q + l) := by
  intro S small
  by_cases emp : S = ∅
  · exact ⟨[],by simp,by simp [emp]⟩
  obtain ⟨x,mx⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨v,d,miss⟩ := earlier (S.erase x) (by have := card_erase_add_one mx; omega)
  have mono : out δ v ∩ S ⊆ {x} := by
    intro a ma
    obtain ⟨h,m⟩ := mem_inter.mp ma
    exact mem_singleton.mpr (by_contra fun ne ↦ disjoint_left.mp miss h (mem_erase.mpr ⟨ne,m⟩))
  have one : (out δ v ∩ S).card ≤ 1 := (card_le_card mono).trans (by simp)
  by_cases z : (out δ v ∩ S).card = 0
  · exact ⟨v,by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z)⟩
  obtain ⟨w,e,h⟩ := pay.thin (S:=S) (v:=v) M (by omega) (by omega) (by omega)
  exact ⟨w++v,by rw [List.length_append]; omega,
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩

#print axioms Schedule.exclude

end Cerny116
