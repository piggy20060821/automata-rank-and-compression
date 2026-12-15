/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Ledger117

/-!
# A marked pair belongs to every later graph
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}

structure Run (E : ℕ → Finset Q) (N : ℕ → Q → Finset Q)
    (K : ℕ → ℕ) (C : ℕ → Finset Q) (I : Finset ℕ) (Y : Finset Q) (z h a : ℕ) : Prop where
  pair : ∀ i ∈ I, (E i).card = 2
  ground : ∀ i ∈ I, E i ⊆ Y
  simple : ∀ i ∈ I, ∀ j ∈ I, E i = E j → i = j
  nested : ∀ i j, i ≤ j → ∀ x, N i x ⊆ N j x
  stays : ∀ i ∈ I, ∀ x ∈ Y, N i x ⊆ Y
  prior : ∀ i ∈ I, ∀ j ∈ I, j < i → ∀ x ∈ E j, E j ⊆ N i x
  cap : ∀ i ∈ I, ∀ x ∈ Y, (N i x).card ≤ K i
  bound : ∀ i ∈ I, K i ≤ Y.card
  pivot : ∀ i ∈ I, E i ⊆ C i
  outside : ∀ i ∈ I, ∀ x ∈ E i, K i ≤ ((N i x) \ C i).card + a
  budget : ∀ i ∈ I, mono (N i) (C i) Y ≤ z*K i + 6*(h*h)

def touches (E : ℕ → Finset Q) (J : Finset ℕ) (x : Q) := J.filter (fun i ↦ x ∈ E i)

def Cross (E : ℕ → Finset Q) (J : Finset ℕ) (F : Finset Q) :=
  ∀ j ∈ J, ∀ x y, E j = {x,y} → ¬(x ∈ F ↔ y ∈ F)

theorem Cross.sub (d : Cross E I F) (s : J ⊆ I) : Cross E J F :=
  fun i m ↦ d i (s m)

theorem Cross.restrict (E : ℕ → Finset Q) (J : Finset ℕ) (F : Finset Q) :
    Cross E (J \ inside E J F) F := by
  intro j h x y id eq
  obtain ⟨mj,n⟩ := mem_sdiff.mp h
  apply n
  apply mem_filter.mpr
  rw [id]
  refine ⟨mj,?_⟩
  by_cases p : x ∈ F
  · exact .inl (insert_subset p (singleton_subset_iff.mpr (eq.mp p)))
  exact .inr (by simp [disjoint_insert_left,p,mt eq.mpr p])

theorem other_end (pair : X.card=2) (mem : x ∈ X) :
    ∃ y, y ∈ X ∧ X = {x,y} := by
  obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp pair
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨v,by simp,rfl⟩
  exact ⟨u,by simp,pair_comm ..⟩

theorem Run.inject (R : Run E N K C I Y z h a) (sub : J ⊆ I)
    (pick : ∀ j ∈ J, ∃ y ∈ U, E j = {x,y}) : J.card ≤ U.card := by
  let _ : Nonempty Q := ⟨x⟩
  choose! f mf eq using pick
  exact card_le_card_of_injOn f mf fun i mi j mj k ↦
    R.simple _ (sub mi) _ (sub mj) (by rw [eq i mi,eq j mj,k])

theorem Run.incidences (R : Run E N K C I Y z h a) (sub : J ⊆ I)
    (mi : i ∈ I) (old : ∀ j ∈ J, j < i) (x : Q) :
    (touches E J x).card ≤ (N i x).card := by
  apply R.inject ((filter_subset _ J).trans sub)
  intro j m
  obtain ⟨mj,h⟩ := mem_filter.mp m
  obtain ⟨y,my,eq⟩ := other_end (R.pair _ (sub mj)) h
  exact ⟨y,R.prior i mi j (sub mj) (old _ mj) x h my,eq⟩

theorem touch_twice (pair : ∀ i ∈ J, (E i).card = 2) (loc : ∀ i ∈ J, E i ⊆ Y) :
    (∑ x ∈ Y, (touches E J x).card) = 2*J.card := by
  have each (i : ℕ) (mi : i ∈ J) :
      (∑ x ∈ Y, if x ∈ E i then 1 else 0) = (2:ℕ) := by
    rw [← sum_filter,show Y.filter (fun x ↦ x ∈ E i) = E i from
      Finset.ext fun x ↦ by simp only [mem_filter]; exact and_iff_right_of_imp (fun m ↦ loc i mi m)]
    simpa using pair _ mi
  simp only [touches,card_eq_sum_ones,sum_filter]
  rw [sum_comm,sum_congr rfl each]
  simp [Nat.mul_comm]

theorem Run.mono_charge (R : Run E N K C I Y z h a) (sub : J ⊆ I)
    (mi : i ∈ I) (le : ∀ j ∈ J, j ≤ i) (S : Finset Q) :
    2 * (inside E J S).card ≤ mono (N i) S Y + 2 := by
  let D := (inside E J S).erase i
  have si : D ⊆ I := (erase_subset ..).trans ((filter_subset ..).trans sub)
  have dec : (inside E J S).card ≤ D.card+1 := by
    by_cases m : i ∈ inside E J S
    · exact (card_erase_add_one m).symm.le
    unfold D
    rw [erase_eq_of_notMem m]
    omega
  have old : 2*D.card ≤ mono (N i) S Y := by
    rw [← touch_twice (E:=E) (fun j mj ↦ R.pair _ (si mj)) (fun j mj ↦ R.ground _ (si mj))]
    apply sum_le_sum
    intro x _
    apply R.inject ((filter_subset _ _).trans si)
    intro j w
    obtain ⟨mj,hx⟩ := mem_filter.mp w
    obtain ⟨ne,f⟩ := mem_erase.mp mj
    obtain ⟨m,c⟩ := mem_filter.mp f
    obtain ⟨y,hy,eq⟩ := other_end (R.pair j (si mj)) hx
    have g := R.prior i mi j (si mj) (lt_of_le_of_ne (le j m) ne) x hx hy
    refine ⟨y,mem_filter.mpr ⟨g,?_⟩,eq⟩
    rcases c with c|c
    · exact iff_of_true (c hx) (c hy)
    exact iff_of_false (disjoint_left.mp c hx) (disjoint_left.mp c hy)
  omega

end Cerny117
