/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Route203
public import Mathlib.Data.Finset.Powerset

/-!
# Fresh pair marks inside triples leave a connected graph

For every cut, use a marked crossing of largest remaining time, if there is any.
One of the other two edges of its triple crosses the cut and has no mark.
-/

@[expose] public section

namespace Cerny203.Wide

open Finset
open scoped Classical

variable {Q : Type*} [DecidableEq Q]

/-- An edge from one side to the other. -/
def Cross (T e : Finset Q) : Prop :=
  (∃ x ∈ e, x ∈ T) ∧ ∃ y ∈ e, y ∉ T

theorem cross_pair {T : Finset Q} {x y : Q} (hx : x ∈ T) (hy : y ∉ T) :
    Cross T {x, y} :=
  ⟨⟨x, by simp, hx⟩, y, by simp, hy⟩

theorem pair_inside {S : Finset Q} {x y : Q} (hx : x ∈ S) (hy : y ∈ S) :
    ({x, y} : Finset Q) ⊆ S := by
  intro z hz
  rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
  · exact hx
  · exact hy

theorem Cross.other {T e S : Finset Q} (cr : Cross T e) (two : e.card = 2)
    (inside : e ⊆ S) (three : S.card = 3) :
    ∃ f : Finset Q, f.card = 2 ∧ f ⊆ S ∧ Cross T f ∧ f ≠ e := by
  obtain ⟨⟨x, xe, hx⟩, y, ye, hy⟩ := cr
  obtain ⟨z, zs, ze⟩ := exists_mem_notMem_of_card_lt_card (show e.card < S.card by omega)
  by_cases hz : z ∈ T
  · refine ⟨{z, y}, card_pair (fun h ↦ hy (h ▸ hz)), pair_inside zs (inside ye),
      cross_pair hz hy, ?_⟩
    intro eq
    exact ze (by rw [← eq]; simp)
  · refine ⟨{x, z}, card_pair (fun h ↦ hz (h ▸ hx)), pair_inside (inside xe) zs,
      cross_pair hx hz, ?_⟩
    intro eq
    exact ze (by rw [← eq]; simp)

variable [Fintype Q]

/-- All unordered pairs, represented by two-element finsets. -/
def pairs (Q : Type*) [Fintype Q] [DecidableEq Q] : Finset (Finset Q) :=
  (univ : Finset Q).powersetCard 2

@[simp] theorem mem_pairs (e : Finset Q) : e ∈ pairs Q ↔ e.card = 2 := by
  simp [pairs, mem_powersetCard]

@[simp] theorem size_pairs (Q : Type*) [Fintype Q] [DecidableEq Q] :
    (pairs Q).card = (Fintype.card Q).choose 2 := by simp [pairs, card_powersetCard]

/-- A graph crossing all nontrivial cuts has at least n-1 edges. -/
theorem cut_size (G : Finset (Finset Q))
    (cut : ∀ T : Finset Q, T.Nonempty → T.card < Fintype.card Q →
      ∃ e ∈ G, e.card = 2 ∧ Cross T e) :
    Fintype.card Q ≤ G.card + 1 := by
  let inside (T : Finset Q) := G.filter (fun e ↦ e ⊆ T)
  have grow (k : ℕ) (hk : k < Fintype.card Q) :
      ∃ T : Finset Q, T.card = k + 1 ∧ k ≤ (inside T).card := by
    induction k with
    | zero =>
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp hk
      exact ⟨{x}, card_singleton x, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨T, size, large⟩ := ih (by omega)
      obtain ⟨e, he, two, ⟨x, xe, hx⟩, y, ye, hy⟩ :=
        cut T (card_pos.mp (by omega)) (by omega)
      have ne : x ≠ y := fun eq ↦ hy (eq ▸ hx)
      have shape := eq_of_subset_of_card_le (pair_inside xe ye)
        (show e.card ≤ ({x, y} : Finset Q).card by rw [two, card_pair ne])
      have fresh : e ∉ inside T := fun h ↦ hy ((mem_filter.mp h).2 ye)
      have sub : insert e (inside T) ⊆ inside (insert y T) := by
        intro f hf
        rcases mem_insert.mp hf with rfl | old
        · refine mem_filter.mpr ⟨he, ?_⟩
          rw [← shape]
          exact pair_inside (mem_insert_of_mem hx) (mem_insert_self _ _)
        · obtain ⟨fg, ft⟩ := mem_filter.mp old
          exact mem_filter.mpr ⟨fg, ft.trans (subset_insert _ _)⟩
      refine ⟨insert y T, by rw [card_insert_of_notMem hy, size], ?_⟩
      have c := card_le_card sub
      rw [card_insert_of_notMem fresh] at c
      omega
  by_cases hp : 0 < Fintype.card Q
  · obtain ⟨T, _, large⟩ := grow (Fintype.card Q - 1) (by omega)
    have le : (inside T).card ≤ G.card := card_le_card (filter_subset _ _)
    omega
  · omega

/-- A remaining-price order on marked edges in a sequence of actual triples. -/
theorem fresh_triple_count (h : ℕ) (P U : ℕ → Finset Q)
    (two : ∀ i ∈ Icc 1 h, (P i).card = 2)
    (three : ∀ i ∈ Icc 1 h, (U i).card = 3)
    (sub : ∀ i ∈ Icc 1 h, P i ⊆ U i)
    (order : ∀ i ∈ Icc 1 h, ∀ j ∈ Icc 1 h, P j ⊆ U i → i ≤ j) :
    h + Fintype.card Q ≤ (pairs Q).card + 1 := by
  let I := Icc 1 h
  let G := (pairs Q) \ I.image P
  have inj : Set.InjOn P ↑I := by
    intro i hi j hj eq
    exact (order i hi j hj (eq ▸ sub i hi)).antisymm (order j hj i hi (eq ▸ sub j hj))
  have card : G.card + h = (pairs Q).card := by
    have all : I.image P ⊆ pairs Q := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      exact (mem_pairs _).mpr (two i hi)
    have eq := card_sdiff_add_card_eq_card all
    rw [card_image_of_injOn inj, show I.card = h by simp [I, Nat.card_Icc]] at eq
    exact eq
  suffices Fintype.card Q ≤ G.card + 1 by omega
  apply cut_size
  intro T nonempty small
  let J := I.filter (fun i ↦ Cross T (P i))
  by_cases active : J.Nonempty
  · let i := J.max' active
    obtain ⟨hi, cr⟩ : i ∈ I ∧ Cross T (P i) := mem_filter.mp (max'_mem J active)
    obtain ⟨f, size, fi, cf, ne⟩ := cr.other (two i hi) (sub i hi) (three i hi)
    refine ⟨f, mem_sdiff.mpr ⟨(mem_pairs _).mpr size, ?_⟩, size, cf⟩
    intro hp
    obtain ⟨j, hj, eq⟩ := mem_image.mp hp
    have ji : j ≤ i := le_max' J _ (mem_filter.mpr ⟨hj, by rw [eq]; exact cf⟩)
    have ij := order i hi j hj (eq ▸ fi)
    exact ne (eq.symm.trans (congrArg P (ji.antisymm ij)))
  · obtain ⟨x, hx⟩ := nonempty
    obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < (univ : Finset Q).card by simpa using small)
    have cs := card_pair (show x ≠ y from fun eq ↦ hy (eq ▸ hx))
    have cr := cross_pair hx hy
    refine ⟨{x, y}, mem_sdiff.mpr ⟨(mem_pairs _).mpr cs, ?_⟩, cs, cr⟩
    intro hp
    obtain ⟨i, hi, eq⟩ := mem_image.mp hp
    exact active ⟨i, mem_filter.mpr ⟨hi, by rw [eq]; exact cr⟩⟩

end Cerny203.Wide
