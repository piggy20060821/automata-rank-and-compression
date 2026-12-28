/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import LengthBound
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.BigOperators

/-!
# Three simultaneous queries in arbitrary characteristic

The aggregate probability guarantee is stated by counting successful seeds.
-/

@[expose] public section

noncomputable section

namespace ThreeRead.Design

open Finset ThreeRead.TreeGate

variable {I : Type*} [Fintype I] [DecidableEq I] {n m : ℕ} (d : Design I n m)
  {M : Type*} [AddCommGroup M]

def encode (x : I → M) (q : Fin n) : M := ∑ i, d.G i q • x i

def read (y : Fin n → M) (j : I) (p : Fin m) : M :=
  y (d.query j p 0) - y (d.query j p 1) - y (d.query j p 2)

theorem exact_read (x : I → M) (j : I) (p : Fin m) : d.read (d.encode x) j p = x j := by
  rw [read, encode, encode, encode, ← sum_sub_distrib, ← sum_sub_distrib]
  calc
    _ = ∑ i, (if i = j then (1 : ℤ) else 0) • x i := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← d.recover i j p, sub_smul, sub_smul]
    _ = _ := by simp [ite_smul]

theorem injective (pos : 0 < m) : Function.Injective (d.encode (M := M)) := by
  intro x y h
  funext i
  have eq := congrArg (fun z ↦ d.read z i ⟨0,pos⟩) h
  simpa only [exact_read] using eq

def linear (F : Type*) [Field F] : (I → F) →ₗ[F] (Fin n → F) where
  toFun := d.encode
  map_add' x y := by
    funext q
    simp only [encode, Pi.add_apply, smul_add, sum_add_distrib]
  map_smul' c x := by
    funext q
    simp only [encode, Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun _ _ ↦ smul_comm _ _ _

theorem linear_apply (F : Type*) [Field F] (x : I → F) :
    d.linear F x = d.encode x := rfl

section Counts

open scoped Classical

def errors (x : I → M) (y : Fin n → M) : ℕ :=
  #{q | y q ≠ d.encode x q}

def good (x : I → M) (y : Fin n → M) (j : I) : ℕ :=
  #{p | d.read y j p = x j}

theorem failed_point (x : I → M) (y : Fin n → M) (j : I) (p : Fin m) :
    ∃ t, d.read y j p ≠ x j → y (d.query j p t) ≠ d.encode x (d.query j p t) := by
  by_cases h : d.read y j p = x j
  · exact ⟨0,fun e ↦ (e h).elim⟩
  by_contra! bad
  have all : ∀ t, y (d.query j p t) = d.encode x (d.query j p t) := fun t ↦ (bad t).2
  apply h
  rw [read, all, all, all]
  exact d.exact_read x j p

theorem charge (x : I → M) (y : Fin n → M) (j : I) :
    m ≤ d.good x y j + d.errors x y := by
  obtain ⟨τ,ht⟩ := Classical.axiomOfChoice (d.failed_point x y j)
  have h : #{p | ¬ d.read y j p = x j} ≤ d.errors x y := by
    refine card_le_card_of_injOn (fun p ↦ d.query j p (τ p)) ?_ ?_
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _, ht p (mem_filter.mp hp).2⟩
    · intro a _ b _ e
      exact (d.disjoint e).1
  have s := card_filter_add_card_filter_not (s := univ) (fun p ↦ d.read y j p = x j)
  rw [card_univ, Fintype.card_fin] at s
  exact s.symm.le.trans (Nat.add_le_add_left h _)

theorem reliable (size : 8 * m = n) (x : I → M) (y : Fin n → M) (j : I)
    (corrupt : 32 * d.errors x y ≤ n) : 3 * m ≤ 4 * d.good x y j := by
  have := d.charge x y j
  omega

end Counts

end ThreeRead.Design

namespace ThreeRead

/-- Every design with this size ratio is an explicit linear locally decodable code. -/
def Works (F : Type*) [Field F] {K n m : ℕ} (d : Design (Fin K) n m) : Prop :=
  Function.Injective (d.linear F) ∧
    ∀ (x : Fin K → F) (y : Fin n → F) (j : Fin K),
      32 * d.errors x y ≤ n → 3 * m ≤ 4 * d.good x y j

theorem works (F : Type*) [Field F] {K n m : ℕ} (d : Design (Fin K) n m)
    (pos : 0 < m) (size : 8*m = n) : Works F d :=
  ⟨d.injective pos, d.reliable size⟩

universe u

/-- The same integer generator and the same ordered query triples work over every field.
Here a is an upper bound for the second binary logarithm of the length. -/
theorem three_queries (K : ℕ) (big : 16 < K) :
    ∃ a n m : ℕ, a^2 ≤ 307328 * Nat.log 2 K * Nat.log 2 (Nat.log 2 K) ∧
      0 < m ∧ 8*m = n ∧ n ≤ 2^(2^a) ∧
      ∃ d : Design (Fin K) n m, ∀ (F : Type u) [Field F], Works F d := by
  obtain ⟨a,bound,n,m,pos,size,price,⟨d⟩⟩ := short_design K big
  exact ⟨a,n,m,bound,pos,size,price,d,fun F _ ↦ works F d pos size⟩

/-- For every fixed r, eventually even the r-th power of the upper bound
on the first binary logarithm of the block length is at most the dimension. -/
theorem subexp_three_queries (r : ℕ) :
    ∃ N : ℕ, ∀ K ≥ N, ∃ e n m : ℕ, e^r ≤ K ∧ 0 < m ∧ 8*m = n ∧ n ≤ 2^e ∧
      ∃ d : Design (Fin K) n m, ∀ (F : Type u) [Field F], Works F d := by
  obtain ⟨N,h⟩ := subexponential r
  refine ⟨N,fun K hk ↦ ?_⟩
  obtain ⟨e,bound,n,m,pos,size,price,⟨d⟩⟩ := h K hk
  exact ⟨e,n,m,bound,pos,size,price,d,fun F _ ↦ works F d pos size⟩

end ThreeRead
