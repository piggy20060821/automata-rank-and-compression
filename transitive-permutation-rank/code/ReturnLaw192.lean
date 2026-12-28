/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TestDeck192

/-!
# Returning distributions by a lottery over true words
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Game

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b J K l m : ℕ} {q ρ σ ε : ℝ}

variable {X R : Set (Q → ℝ)} {U : Finset (Finset Q)} {t : ℕ}

def midClosed (R : Set (Q → ℝ)) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, (2:ℝ)⁻¹ • (x+y) ∈ R

/-- A single actual return word p is in the support for every input distribution.
Other words and their probabilities may depend on that distribution.
Return time is paid in original input letters. -/
def Returns (δ : A → Q → Q) (R : Set (Q → ℝ)) (p : List A) (b : ℕ) : Prop :=
  ∀ f : Q → ℝ, 0 ≤ f → mass f = 1 →
    ∃ (W : Finset (List A)) (π : List A → ℝ), p ∈ W ∧
      (∀ w ∈ W, w.length ≤ b ∧ 0 < π w) ∧ (∑ w ∈ W, π w) = 1 ∧
      (∑ w ∈ W, π w • act δ w f) ∈ R

theorem Returns.cap (ret : Returns δ R p b) (nn : 0 ≤ f) (prob : mass f = 1)
    (upper : capped (deck δ U (b+t)) h f) :
    ∃ g ∈ R, capped (deck δ U t) h g ∧ ∀ S ∈ deck δ U t,
      test S g = h → test (pre δ p S) f = h := by
  obtain ⟨W,π,mem,step,tot,inc⟩ := ret f nn prob
  refine ⟨_,inc,?_⟩
  have ub (S) (s : S ∈ deck δ U t) (w) (i : w ∈ W) :
      π w * test S (act δ w f) ≤ π w * h :=
    mul_le_mul_of_nonneg_left (upper.act (Nat.add_le_add_right (step w i).1 t) S s)
      (step w i).2.le
  have eq : ∑ w ∈ W, π w*h = h := by rw [← sum_mul,tot,one_mul]
  constructor
  · intro S s
    simp only [map_sum,map_smul,smul_eq_mul]
    exact (sum_le_sum (ub S s)).trans eq.le
  · intro S s tight
    simp only [map_sum,map_smul,smul_eq_mul] at tight
    rw [test_pre]
    have l := upper.act (Nat.add_le_add_right (step p mem).1 t) S s
    by_contra bad
    have strict : π p * test S (act δ p f) < π p * h :=
      mul_lt_mul_of_pos_left (lt_of_le_of_ne l bad) (step p mem).2
    have j := sum_lt_sum (ub S s) ⟨p,mem,strict⟩
    rw [tight,eq] at j
    exact (lt_irrefl h) j

#print axioms Returns.cap

end Game

end Cerny192
