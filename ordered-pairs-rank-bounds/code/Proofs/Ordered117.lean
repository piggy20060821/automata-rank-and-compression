/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Slots117

/-!
# Projecting ordered pairs without losing the order of first occurrences
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}

/-- For each mark, both endpoints are positive for the first time among
these pairs. Monochromatic older pairs must therefore be negative. -/
theorem positive_first {P : ℕ → Finset Q} {A : ℕ → Finset Q}
    (ground : ∀ i ∈ J, P i ⊆ Y) (pair : ∀ i ∈ J, (P i).card=2)
    (sub : ∀ i ∈ J, A i ⊆ Y) (pos : ∀ i ∈ J, P i ⊆ A i)
    (fresh : ∀ i ∈ J, ∀ j ∈ J, j < i → ¬P j ⊆ A i)
    (budget : ∀ i ∈ J, (inside P (earlier J i) (A i)).card+1 ≤ d*d) :
    J.card ≤ (d+1)*Y.card := by
  apply Colored.bound (E:=P)
  refine ⟨pair,ground,?_,?_⟩
  · intro i mi j mj eq
    by_contra n
    rcases lt_or_gt_of_ne n with lt|gt
    · exact fresh j mj i mi lt (eq.symm ▸ pos j mj)
    exact fresh i mi j mj gt (eq ▸ pos i mi)
  intro B bj ne
  let i := B.max' ne
  have mb : i ∈ B := max'_mem ..
  have mi := bj mb
  refine ⟨i,mb,A i,sub _ mi,pos _ mi,?_,?_⟩
  · have inc : inside P B (A i) ⊆ insert i (inside P (earlier J i) (A i)) := by
      intro j mj
      obtain ⟨m,c⟩ := mem_filter.mp mj
      by_cases n : j=i
      · exact mem_insert.mpr (.inl n)
      exact mem_insert.mpr (.inr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨bj m,lt_of_le_of_ne (le_max' B j m) n⟩,c⟩))
    exact (card_le_card inc).trans ((card_insert_le ..).trans (budget _ mi))
  intro z _
  apply le_trans (b:=({i}:Finset ℕ).card) _ (card_singleton i).le
  apply card_le_card
  intro j mj
  obtain ⟨m,_,u⟩ := mem_filter.mp mj
  apply mem_singleton.mpr
  exact (le_max' B j m).eq_of_not_lt (fun l ↦ fresh _ mi _ (bj m) l u)

def liftPair (u v : Q) : Finset (Q ⊕ Q) := {Sum.inl u, Sum.inr v}

def liftSide (Z : Finset (Q ⊕ Q)) (S : Finset Q) :=
  Z.filter fun u ↦ Sum.elim id id u ∉ S

theorem lift_sides {u v x y : Q} {Z : Finset (Q ⊕ Q)}
    (sub : liftPair u v ⊆ Z) (l : u ∉ S ↔ x ∈ S) (r : v ∉ S ↔ y ∈ S) :
    (liftPair u v ⊆ liftSide Z S ↔ ({x,y} : Finset Q) ⊆ S) ∧
    (Disjoint (liftPair u v) (liftSide Z S) ↔ Disjoint ({x,y} : Finset Q) S) := by
  have a : Sum.inl u ∈ Z := sub (mem_insert_self ..)
  have b : Sum.inr v ∈ Z := sub (mem_insert_of_mem (mem_singleton_self _))
  simp [liftPair,liftSide,a,b,disjoint_insert_left,l,r,insert_subset_iff]

end Cerny117
