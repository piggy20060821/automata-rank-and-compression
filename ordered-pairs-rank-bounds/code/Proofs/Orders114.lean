/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Bipartite114
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Ordered pairs with a different coloring at every time
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset

variable {Q : Type*} [DecidableEq Q] {E : ℕ → Finset Q} {I J : Finset ℕ}
    {Y U V S : Finset Q} {d l : ℕ}

def inside (E : ℕ → Finset Q) (J : Finset ℕ) (S : Finset Q) : Finset ℕ :=
  J.filter fun j ↦ E j ⊆ S ∨ Disjoint (E j) S

def incident (E : ℕ → Finset Q) (J : Finset ℕ) (S : Finset Q) (z : Q) : Finset ℕ :=
  J.filter fun j ↦ z ∈ E j ∧ E j ⊆ S

/-- Each subfamily can use the color class of its last edge. Only the
two ends of that edge need the local bound. -/
structure Colored (E : ℕ → Finset Q) (I : Finset ℕ) (Y : Finset Q) (d l : ℕ) : Prop where
  pair : ∀ i ∈ I, (E i).card = 2
  ground : ∀ i ∈ I, E i ⊆ Y
  simple : ∀ i ∈ I, ∀ j ∈ I, E i = E j → i = j
  color : ∀ J ⊆ I, J.Nonempty → ∃ i ∈ J, ∃ S ⊆ Y,
    E i ⊆ S ∧ (inside E J S).card ≤ d*d ∧
      ∀ z ∈ E i, (incident E J S z).card ≤ l

private theorem orient {F : Finset Q} (c : F.card = 2) (sub : F ⊆ Y)
    (hit : ¬(F ⊆ S ∨ Disjoint F S)) :
    ∃ x ∈ S, ∃ y ∈ Y \ S, F = {x,y} := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp c
  have mx : x ∈ Y := sub (mem_insert_self ..)
  have my : y ∈ Y := sub (mem_insert_of_mem (mem_singleton_self _))
  by_cases hx : x ∈ S
  · have no : y ∉ S := fun h ↦ hit (.inl (insert_subset hx (singleton_subset_iff.mpr h)))
    exact ⟨x,hx,y,mem_sdiff.mpr ⟨my,no⟩,rfl⟩
  have hy : y ∈ S := by
    by_contra h
    exact hit (.inr (by simp [disjoint_insert_left,hx,h]))
  exact ⟨y,hy,x,mem_sdiff.mpr ⟨mx,hx⟩,pair_comm ..⟩

variable {x y : ℕ → Q}

theorem Colored.split (C : Colored E I Y d l) (sub : J ⊆ I)
    (label : ∀ i ∈ J, E i = {x i,y i}) :
    Split x y J d l := by
  constructor
  · intro i mi j mj eq eq'
    exact C.simple i (sub mi) j (sub mj) (by rw [label i mi,label j mj,eq,eq'])
  · intro T st ne
    obtain ⟨i,mi,S,_,ss,sz,atZ⟩ := C.color T (st.trans sub) ne
    have f : ∀ j ∈ T, E j = {x j,y j} := fun j mj ↦ label j (st mj)
    have hx : x i ∈ E i := by rw [f i mi]; simp
    have hy : y i ∈ E i := by rw [f i mi]; simp
    refine ⟨i,mi,S,ss hx,ss hy,(card_le_card ?_).trans sz,
      (card_le_card ?_).trans (atZ _ hx),(card_le_card ?_).trans (atZ _ hy)⟩
    · intro j mj
      obtain ⟨m,h⟩ := mem_filter.mp mj
      refine mem_filter.mpr ⟨m,?_⟩
      rw [f j m]
      by_cases a : x j ∈ S
      · exact .inl (insert_subset a (singleton_subset_iff.mpr (h.mp a)))
      exact .inr (by simp [disjoint_insert_left,a,mt h.mpr a])
    · intro j mj
      obtain ⟨m,p,u⟩ := mem_filter.mp mj
      apply mem_filter.mpr
      rw [f j m,p]
      exact ⟨m,mem_insert_self ..,insert_subset (ss hx) (singleton_subset_iff.mpr u)⟩
    · intro j mj
      obtain ⟨m,p,u⟩ := mem_filter.mp mj
      apply mem_filter.mpr
      rw [f j m,p]
      exact ⟨m,mem_insert_of_mem (mem_singleton_self _),
        insert_subset u (singleton_subset_iff.mpr (ss hy))⟩

theorem Colored.product (C : Colored E I Y d l) (small : Y.card ≤ 2*d) :
    I.card ≤ (d+l)*Y.card := by
  have sub (i : ℕ) (m : i ∈ I) : E i ∈ Y.powersetCard 2 :=
    mem_powersetCard.mpr ⟨C.ground i m,C.pair i m⟩
  have count := card_le_card_of_injOn E (s:=I) (t:=Y.powersetCard 2)
    (fun _ m ↦ sub _ m) C.simple
  rw [card_powersetCard,Nat.choose_two_right] at count
  have t := Nat.mul_le_mul_left Y.card (show Y.card-1 ≤ 2*(d+l) by omega)
  rw [Nat.mul_left_comm, Nat.mul_comm Y.card (d+l)] at t
  omega

/-- A sharp-order bound from the cut budget. No common bipartition is assumed. -/
theorem Colored.bound (C : Colored E I Y d l) : I.card ≤ (d+l)*Y.card := by
  classical
  by_cases hs : Y.card ≤ 2*d
  · exact C.product hs
  by_cases e : I = ∅
  · simp [e]
  obtain ⟨i,mi,S,sy,_,sz,_⟩ := C.color I (Subset.refl _) (nonempty_iff_ne_empty.mpr e)
  let J := I \ inside E I S
  have sub : J ⊆ I := sdiff_subset
  have cut (j : ℕ) (mj : j ∈ J) : ¬(E j ⊆ S ∨ Disjoint (E j) S) :=
    fun h ↦ (mem_sdiff.mp mj).2 (mem_filter.mpr ⟨sub mj,h⟩)
  have ne := card_pos.mp (show 0 < (E i).card by rw [C.pair i mi]; decide)
  let _ : Nonempty Q := ⟨ne.choose⟩
  choose! x hx y hy label using
    fun j (mj : j ∈ J) ↦ orient (C.pair j (sub mj)) (C.ground j (sub mj)) (cut j mj)
  have part := card_sdiff_add_card_eq_card sy
  have b := (C.split sub label).bound (Subset.refl J) hx hy (by omega)
  rw [show S.card+(Y \ S).card = Y.card by omega] at b
  have total : J.card+(inside E I S).card = I.card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  omega

#print axioms Colored.bound

end Cerny114
