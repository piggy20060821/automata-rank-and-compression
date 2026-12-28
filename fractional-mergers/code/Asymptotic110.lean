/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Universal110

/-!
# Subquadratic loss implies uniform subcubic word lengths for all attainable ranks
-/

@[expose] public section

noncomputable section

namespace Cerny110

open Finset Cerny104 Cerny105

variable {I : Type*} {Q A : I → Type*} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]

/-- For each fraction 1/k, sufficiently large members lose at most that fraction
under all words of length at most n²/G, with G allowed to depend on k. -/
def Thin (δ : ∀ i, A i → Q i → Q i) :=
  ∀ k : ℕ, 0 < k → ∃ G N : ℕ, 0 < G ∧
    ∀ i : I, N ≤ Fintype.card (Q i) → ∀ w : List (A i),
      G*w.length ≤ Fintype.card (Q i)*Fintype.card (Q i) →
      Fintype.card (Q i) ≤ (out (δ i) w).card + Fintype.card (Q i)/k

def Subcubic (δ : ∀ i, A i → Q i → Q i) :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ,
    ∀ i : I, N ≤ Fintype.card (Q i) → ∀ r : ℕ, (∃ v, (out (δ i) v).card ≤ r) →
      ∃ w : List (A i), k*w.length ≤ Fintype.card (Q i)^3 ∧ (out (δ i) w).card ≤ r

def ResetSubcubic (δ : ∀ i, A i → Q i → Q i) :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ i : I, N ≤ Fintype.card (Q i) →
    (∃ v, (out (δ i) v).card = 1) →
      ∃ w : List (A i), k*w.length ≤ Fintype.card (Q i)^3 ∧ (out (δ i) w).card = 1

variable {δ : ∀ i, A i → Q i → Q i}

theorem Thin.finite_tests (a : Thin δ) :
    ∃ g : ℕ → ℕ, ∀ K : ℕ, ∃ N : ℕ, ∀ i : I, N ≤ Fintype.card (Q i) →
      Tests (δ i) g K := by
  classical
  have b : ∀ k : ℕ, ∃ G N : ℕ, 0 < k →
      ∀ i : I, N ≤ Fintype.card (Q i) → ∀ w : List (A i),
        G*w.length ≤ Fintype.card (Q i)*Fintype.card (Q i) →
        Fintype.card (Q i) ≤ (out (δ i) w).card + Fintype.card (Q i)/k := by
    intro k
    by_cases p : 0 < k
    · obtain ⟨G,N,_,e⟩ := a k p
      exact ⟨G,N,fun _ ↦ e⟩
    exact ⟨0,0,fun h ↦ (p h).elim⟩
  let g := fun k ↦ Classical.choose (b k)
  let f := fun k ↦ Classical.choose (Classical.choose_spec (b k))
  have use := fun k ↦ Classical.choose_spec (Classical.choose_spec (b k))
  refine ⟨g, fun K ↦ ⟨(range (K+1)).sup f,?_⟩⟩
  intro i enough k pk le w hw
  have up : f k ≤ (range (K+1)).sup f := le_sup (f:=f) (mem_range.mpr (by omega))
  exact use k pk i (up.trans enough) w hw

/-- The same cutoff N works for all target ranks simultaneously. -/
theorem Thin.subcubic (a : Thin δ) : Subcubic δ := by
  intro k p
  obtain ⟨g,c⟩ := a.finite_tests
  obtain ⟨N,l⟩ := c (gate g k)
  refine ⟨max N (gate g k),?_⟩
  intro i size r possible
  obtain ⟨high,large⟩ := max_le_iff.mp size
  exact (l i high).all_ranks p le_rfl large possible

theorem Thin.reset (a : Thin δ) : ResetSubcubic δ := by
  intro k p
  obtain ⟨N,n⟩ := a.subcubic k p
  refine ⟨N,?_⟩
  intro i size sync
  obtain ⟨v,m⟩ := sync
  obtain ⟨w,c,l⟩ := n i size 1 ⟨v,m.le⟩
  have pos : 0 < Fintype.card (Q i) := (show 0 < (out (δ i) v).card by omega).trans_le
    (card_le_univ _)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  have q : 0 < (out (δ i) w).card := card_pos.mpr ⟨_,run_mem (mem_univ x) _ w⟩
  exact ⟨w,c,by omega⟩

#print axioms Cerny110.Thin.subcubic
#print axioms Cerny110.Thin.reset

end Cerny110
