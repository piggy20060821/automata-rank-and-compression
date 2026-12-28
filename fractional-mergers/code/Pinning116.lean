/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Simultaneous116

/-!
# Prices force a full preimage that every short word must hit
-/

@[expose] public section

noncomputable section

namespace Cerny116

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

def Pinned (δ : A → Q → Q) (v : List A) (q : Q) (t : ℕ) :=
  ∀ u : List A, u.length ≤ t → q ∈ out δ (u++v)

theorem pin (E : Exclude δ k l) (fail : ¬ Exclude δ (k+1) (t+l)) :
    ∃ v : List A, v.length ≤ l ∧ ∃ q, Pinned δ v q t := by
  unfold Exclude at fail
  push Not at fail
  obtain ⟨S,h,bad⟩ := fail
  have pos : S.Nonempty := nonempty_iff_ne_empty.mpr (fun empty ↦
    bad [] (by simp) (by simp [empty]))
  obtain ⟨q,mq⟩ := pos
  obtain ⟨v,c,miss⟩ := E (S.erase q) (by have := card_erase_add_one mq; omega)
  refine ⟨v,c,q,fun u d ↦ ?_⟩
  by_contra no
  apply bad (u++v) (by rw [List.length_append]; omega)
  refine disjoint_left.mpr ?_
  intro y my h
  have ne : y ≠ q := fun eq ↦ no (eq ▸ my)
  rw [out_append] at my
  exact disjoint_left.mp miss (go_sub _ _ _ my) (mem_erase.mpr ⟨ne,h⟩)

theorem Pinned.covers (H : Pinned δ v x (t+(Fintype.card Q-1)))
    (sc : TransitiveAction δ) :
    Covers δ x (Fintype.card Q-1+v.length) t := by
  have m := H [] (by simp)
  rw [List.nil_append] at m
  obtain ⟨p,_,e⟩ := mem_go.mp m
  intro y
  obtain ⟨u,d,r⟩ := sc.short y p
  refine ⟨u++v,by rw [List.length_append]; omega,
    by rw [run_cat,Function.comp_apply,r,e],?_⟩
  intro w cw
  rw [← List.append_assoc]
  exact H (w++u) (by rw [List.length_append]; omega)

theorem Pinned.press (H : Pinned δ v x t) (M : AllTargets δ)
    (budget : u.length + (Fintype.card Q-1) ≤ t) (two : 1 < (out δ u).card) :
    ∃ w : List A, w.length ≤ Fintype.card Q-1+v.length ∧
      (out δ (u++w)).card < (out δ u).card := by
  by_cases small : (out δ v).card ≤ 1
  · refine ⟨v,by omega,?_⟩
    rw [out_append]
    exact (card_le_card (go_sub ..)).trans_lt (by omega)
  obtain ⟨w,c,z⟩ := projected (M.avoid (P:={x}) v (by simpa using not_le.mp small))
    (singleton_nonempty _) (out δ u)
  rw [card_singleton] at c
  refine ⟨w++v,by rw [List.length_append]; omega,?_⟩
  rw [out_append]
  refine z.resolve_left (not_not.mpr (singleton_subset_iff.mpr ?_))
  have m := H (u++w) (by rw [List.length_append]; omega)
  rwa [List.append_assoc,out_append] at m

/-- Apply any increasing price grid, stopping at the *first* unsuccessful
level. In particular the level need not be chosen before seeing the action. -/
theorem first_failure (g : ℕ → ℕ) (mono : Monotone g) (fail : ¬ Exclude δ k (g k)) :
    ∃ i < k, Exclude δ i (g i) ∧ ∃ v : List A, v.length ≤ g i ∧
      ∃ q, Pinned δ v q (g (i+1) - g i) := by
  induction k with
  | zero =>
    exfalso
    apply fail
    intro S c
    exact ⟨[],by simp,by simp [card_eq_zero.mp (by omega : S.card = 0)]⟩
  | succ k ih =>
    change ¬ Exclude δ (k+1) (g (k+1)) at fail
    by_cases ok : Exclude δ k (g k)
    · refine ⟨k,by omega,ok,pin ok ?_⟩
      have : g k ≤ g (k+1) := mono (Nat.le_succ k)
      exact fun yes ↦ fail (yes.mono le_rfl (by omega))
    obtain ⟨i,d,h⟩ := ih ok
    exact ⟨i,by omega,h⟩

theorem grid (sz : 0 < Fintype.card Q) (g : ℕ → ℕ) (mono : Monotone g) (z₀ : List A) (k : ℕ)
    (slow : ∀ w : List A, (out δ w).card ≤ (out δ z₀).card →
      (Fintype.card Q - max (out δ z₀).card (Fintype.card Q/(k+1))) * g k +
        (Fintype.card Q/(k+1) - (out δ z₀).card) * (Fintype.card Q).choose 2 < w.length) :
    ∃ i < k, Exclude δ i (g i) ∧ ∃ v : List A, v.length ≤ g i ∧
      ∃ q, Pinned δ v q (g (i+1) - g i) := by
  apply first_failure _ mono
  intro h
  obtain ⟨w,d,c⟩ := h.breaks.pay sz z₀
  rw [min_eq_left (Nat.div_le_self ..)] at c
  exact not_lt_of_ge c (slow w d)

#print axioms grid
#print axioms Pinned.press

end Cerny116
