/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Radii110
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# An ordered bipartite graph with a small cut at each last edge
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset

variable {Q : Type*} [DecidableEq Q] {x y : ℕ → Q} {I J : Finset ℕ}
    {A B S : Finset Q} {d l : ℕ}

/-- Endpoints are ordered consistently with a fixed bipartition. -/
structure Split (x y : ℕ → Q) (I : Finset ℕ) (d l : ℕ) : Prop where
  simple : ∀ i ∈ I, ∀ j ∈ I, x i = x j → y i = y j → i = j
  last : ∀ J ⊆ I, J.Nonempty → ∃ i ∈ J, ∃ S : Finset Q,
    x i ∈ S ∧ y i ∈ S ∧
    (J.filter (fun j ↦ (x j ∈ S ↔ y j ∈ S))).card ≤ d*d ∧
    (J.filter (fun j ↦ x j = x i ∧ y j ∈ S)).card ≤ l ∧
    (J.filter (fun j ↦ y j = y i ∧ x j ∈ S)).card ≤ l

theorem product_cap (H : Split x y I d l) (sub : J ⊆ I)
    (hx : ∀ j ∈ J, x j ∈ A) (hy : ∀ j ∈ J, y j ∈ B) :
    J.card ≤ A.card*B.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun j ↦ (x j,y j)) ?_ ?_
  · exact fun j hj ↦ mem_product.mpr ⟨hx j hj,hy j hj⟩
  · intro i hi j hj eq
    exact H.simple i (sub hi) j (sub hj) (congrArg Prod.fst eq) (congrArg Prod.snd eq)

private theorem small_product {a b : ℕ} (large : d ≤ max a b)
    (small : min a b ≤ d) (l : ℕ) :
    a*b+d*d ≤ (d+l)*(a+b) := by
  have ext : d*(a+b) ≤ (d+l)*(a+b) := Nat.mul_le_mul_right _ (by omega)
  apply le_trans _ ext
  rcases le_total a b with p|p
  · have c : a ≤ d := by omega
    have e : d ≤ b := by omega
    nlinarith [Nat.mul_le_mul_right b c,Nat.mul_le_mul_right d c,
      Nat.mul_le_mul_right (d-a) e]
  · have c : b ≤ d := by omega
    have e : d ≤ a := by omega
    nlinarith [Nat.mul_le_mul_right (d-b) e]

/-- If there are few vertices on the opposite side outside S, the pivot can
be removed with all its incident edges at cost at most the number of those
vertices plus the stated allowance. -/
private theorem peel {a : Q}
    (unique : ∀ i ∈ J, ∀ j ∈ J, x i = x j → y i = y j → i = j)
    (hy : ∀ j ∈ J, y j ∈ B)
    (low : (J.filter (fun j ↦ x j = a ∧ y j ∈ S)).card ≤ l)
    (few : (B \ S).card ≤ d) :
    J.card ≤ (J.filter (fun j ↦ x j ≠ a)).card + (d+l) := by
  let T := J.filter (fun j ↦ x j = a ∧ y j ∉ S)
  have count : T.card ≤ (B \ S).card := by
    refine card_le_card_of_injOn y ?_ ?_
    · intro j m
      obtain ⟨mj,_,ny⟩ := mem_filter.mp (show j ∈ T from m)
      exact mem_sdiff.mpr ⟨hy j mj,ny⟩
    · intro i hi j hj eq
      obtain ⟨mi,xi,_⟩ := mem_filter.mp (show i ∈ T from hi)
      obtain ⟨mj,xj,_⟩ := mem_filter.mp (show j ∈ T from hj)
      exact unique i mi j mj (xi.trans xj.symm) eq
  have decomp : J ⊆ J.filter (fun j ↦ x j ≠ a) ∪
      (T ∪ J.filter (fun j ↦ x j = a ∧ y j ∈ S)) := by
    intro j mj
    by_cases p : x j = a
    · by_cases h : y j ∈ S
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mj,p,h⟩))
      exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mj,p,h⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mj,p⟩)
  exact (card_le_card decomp).trans ((card_union_le ..).trans
    (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add (count.trans few) low)) _))

private theorem split_count (J : Finset ℕ) (x y : ℕ → Q) (S : Finset Q) :
    J.card ≤ (J.filter (fun j ↦ x j ∈ S ∧ y j ∉ S)).card +
      (J.filter (fun j ↦ x j ∉ S ∧ y j ∈ S)).card +
      (J.filter (fun j ↦ (x j ∈ S ↔ y j ∈ S))).card := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases X : x j ∈ S <;> by_cases Y : y j ∈ S <;> simp [X,Y]

/-- The negative d² term pays for splitting one bipartite rectangle in two. -/
theorem Split.bound (H : Split x y I d l) (sub : J ⊆ I)
    (hx : ∀ j ∈ J, x j ∈ A) (hy : ∀ j ∈ J, y j ∈ B)
    (large : d ≤ max A.card B.card) :
    J.card + d*d ≤ (d+l)*(A.card+B.card) := by
  suffices reduce : ∀ k : ℕ, ∀ (T : Finset ℕ) (U V : Finset Q),
      U.card+V.card=k → T ⊆ I → (∀ j ∈ T, x j ∈ U) → (∀ j ∈ T, y j ∈ V) →
      d ≤ max U.card V.card → T.card+d*d ≤ (d+l)*(U.card+V.card) from
    reduce _ J A B rfl sub hx hy large
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T U V totals small X Y big
    by_cases base : min U.card V.card ≤ d
    · exact (Nat.add_le_add_right (product_cap H small X Y) _).trans
        (small_product big base l)
    by_cases empty : T = ∅
    · simp only [empty,card_empty,zero_add]
      exact Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨i,mi,S,xs,ys,cut,lowX,lowY⟩ := H.last T small (nonempty_iff_ne_empty.mpr empty)
    have uniq (i : ℕ) (a : i ∈ T) (j : ℕ) (b : j ∈ T) :
        x i = x j → y i = y j → i = j := H.simple i (small a) j (small b)
    have xi := X i mi
    have yi := Y i mi
    by_cases fewV : (V \ S).card ≤ d
    · have cnt := peel uniq Y lowX fewV
      have card := card_erase_add_one xi
      have used := ih ((U.erase (x i)).card+V.card) (by omega)
        (T.filter fun j ↦ x j ≠ x i) (U.erase (x i)) V rfl
        ((filter_subset ..).trans small) (fun j h ↦
          mem_erase.mpr ⟨(mem_filter.mp h).2,X j (mem_filter.mp h).1⟩)
        (fun j h ↦ Y j (mem_filter.mp h).1) (by omega)
      rw [show U.card+V.card = (U.erase (x i)).card+V.card+1 by omega, Nat.mul_succ]
      omega
    by_cases fewU : (U \ S).card ≤ d
    · have cnt := peel (x:=y) (y:=x)
        (fun i a j b eq eq' ↦ uniq i a j b eq' eq) X lowY fewU
      have card := card_erase_add_one yi
      have used := ih (U.card+(V.erase (y i)).card) (by omega)
        (T.filter fun j ↦ y j ≠ y i) U (V.erase (y i)) rfl
        ((filter_subset ..).trans small) (fun j h ↦ X j (mem_filter.mp h).1)
        (fun j h ↦ mem_erase.mpr ⟨(mem_filter.mp h).2,Y j (mem_filter.mp h).1⟩)
        (by omega)
      rw [show U.card+V.card = U.card+(V.erase (y i)).card+1 by omega,Nat.mul_succ]
      omega
    have au := card_sdiff_add_card_inter U S
    have av := card_sdiff_add_card_inter V S
    have left := ih ((U ∩ S).card+(V \ S).card) (by omega)
      (T.filter fun j ↦ x j ∈ S ∧ y j ∉ S) (U ∩ S) (V \ S) rfl
      ((filter_subset ..).trans small)
      (fun j h ↦ mem_inter.mpr ⟨X j (mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)
      (fun j h ↦ mem_sdiff.mpr ⟨Y j (mem_filter.mp h).1,(mem_filter.mp h).2.2⟩)
      (by omega)
    have right := ih ((U \ S).card+(V ∩ S).card) (by omega)
      (T.filter fun j ↦ x j ∉ S ∧ y j ∈ S) (U \ S) (V ∩ S) rfl
      ((filter_subset ..).trans small)
      (fun j h ↦ mem_sdiff.mpr ⟨X j (mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)
      (fun j h ↦ mem_inter.mpr ⟨Y j (mem_filter.mp h).1,(mem_filter.mp h).2.2⟩)
      (by omega)
    have both := Nat.add_le_add left right
    rw [← Nat.mul_add,show (U ∩ S).card+(V \ S).card+((U \ S).card+(V ∩ S).card)
      = U.card+V.card by omega] at both
    have := split_count T x y S
    omega

end Cerny114
