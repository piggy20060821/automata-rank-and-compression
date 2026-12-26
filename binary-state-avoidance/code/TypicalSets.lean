/-
Simultaneous avoidance of a target drawn from all k-subsets.
A local corollary for author review, using the original project.
-/
module

public import Density166

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Cerny104
open scoped Classical

theorem scaled_choose {b r n : ℕ} (p : 1 ≤ b) (h : b*r ≤ n) (k : ℕ) :
    b^k * r.choose k ≤ n.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have f : b*(r-k) ≤ n-k := by
      rw [Nat.mul_sub]
      have : k ≤ b*k := Nat.le_mul_of_pos_left k p
      omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
    rw [Nat.mul_assoc, Nat.choose_succ_right_eq, Nat.choose_succ_right_eq]
    calc
      b^(k+1) * (r.choose k * (r-k)) =
          (b^k * r.choose k) * (b*(r-k)) := by ring
      _ ≤ n.choose k * (n-k) := Nat.mul_le_mul ih f

variable {Q : Type} [Fintype Q] {δ : Bool → Q → Q} {P : Finset Q} {b n : ℕ}

/-- A word omits the whole target, simultaneously, from the full image. -/
def omitsAll (δ : Bool → Q → Q) (w : List Bool) (X : Finset Q) : Prop :=
  ∀ y ∈ X, ∀ x, run δ w x ≠ y

def quickSets (δ : Bool → Q → Q) (b n k : ℕ) : Finset (Finset Q) :=
  (univ.powersetCard k).filter fun X ↦
    ∃ w : List Bool, omitsAll δ w X ∧ (640*b)^3 * Nat.log 2 n * w.length^2 < n^3

/-- Every proper target can be avoided, and at most a 1/b^k fraction of
k-subsets admit an input below the threshold. The same automaton works for all k. -/
theorem Profile.typical (g : Profile δ P b n) (p : 2 ≤ b) (k : ℕ) (hk : k < n) :
    (∀ X : Finset Q, X.card = k → ∃ w : List Bool, omitsAll δ w X) ∧
    b^k * (quickSets δ b n k).card ≤ n.choose k := by
  constructor
  · intro X hX
    have lt : X.card < (univ : Finset Q).card := by rw [card_univ,g.order,hX]; exact hk
    obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨w,_,z,hw⟩ := g.reset
    obtain ⟨u,hu⟩ := g.route z t
    refine ⟨w++u,?_⟩
    intro y hy x h
    rw [run_cat,Function.comp_apply,hw x,hu] at h
    exact ht (h.symm ▸ hy)
  · let R := (univ : Finset Q) \ P
    have small : b*R.card ≤ n := by
      unfold R
      rw [card_sdiff_of_subset (subset_univ _),card_univ,g.order,Nat.mul_sub]
      have g' := g.count
      rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm n b] at g'
      omega
    have sub : quickSets δ b n k ⊆ R.powersetCard k := by
      intro X hX
      obtain ⟨hm,w,hw,len⟩ := mem_filter.mp hX
      refine mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp hm).2⟩
      intro y hy
      exact mem_sdiff.mpr ⟨mem_univ _,fun hp ↦
        len.not_ge (g.slow y hp w (hw y hy))⟩
    refine (Nat.mul_le_mul_left (b^k) (card_le_card sub)).trans ?_
    rw [card_powersetCard]
    exact scaled_choose (by omega) small k

theorem typical_avoidance (b n : ℕ) (p : 2 ≤ b) (a : 640*b ≤ n) :
    ∃ (Q : Type) (_ : Fintype Q) (δ : Bool → Q → Q) (P : Finset Q),
      Profile δ P b n ∧ ∀ k : ℕ, k < n →
      (∀ X : Finset Q, X.card = k → ∃ w : List Bool, omitsAll δ w X) ∧
        b^k * (quickSets δ b n k).card ≤ n.choose k := by
  obtain ⟨Q,inst,δ,P,g⟩ := dense_avoidance b n p a
  exact ⟨Q,inst,δ,P,g,fun k hk ↦ g.typical p k hk⟩

#print axioms typical_avoidance

end Cerny166
