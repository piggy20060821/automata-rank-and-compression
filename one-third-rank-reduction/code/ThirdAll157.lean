/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Sew157

/-!
# One-third rank bounds without connectivity or letter restrictions
-/

@[expose] public section

noncomputable section

namespace Cerny157

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W B Y X S : Finset Q} {a b x y z : Q} {u p v q w : List A}
    {h j k L H M U t s c d n r m i T l g J K : ℕ}
open Cerny156.Rigid Cerny156.Reserve Cerny156.Book Cerny156.Crossing
open Cerny157.Block
variable {F : Finset Q} {e b₀ m₀ a₀ t₀ r₀ ρ κ N P D V : ℕ}
open Cerny114
variable {π : ℕ → ℕ}

universe u₁ u₂

/-- Every finite transformation action can make at least two thirds
of the requested rank reduction in uniformly subcubic time. -/
theorem partial_third (s : ℕ) (ps : 0 < s) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ {Q : Type u₁} {A : Type u₂} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q), N ≤ Fintype.card Q → ∀ v : List A,
      ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧ ((out δ w).card ≤ (out δ v).card ∨
        3*(out δ w).card+2 ≤ Fintype.card Q+2*(out δ v).card) := by
  obtain ⟨M,low,b⟩ := connected_third.{u₁,u₂} ps
  refine ⟨max 3 (s*M),le_max_left ..,?_⟩
  intro Q A _ _ δ big v
  let n := Fintype.card Q
  have e : s*M ≤ n := (le_max_right ..).trans big
  have sn : s ≤ n := (Nat.le_mul_of_pos_right s (ps.trans_le low)).trans e
  have localCost (S : Finset Q) (cl : Closed δ S) (sc : Inside δ S) :
      ThirdCost δ S s (n*n) v := by
    by_cases small : s*S.card ≤ n
    · obtain ⟨w,c,k⟩ := small_price cl small v
      exact ⟨w,c,.inl k⟩
    have m : M ≤ S.card := Nat.le_of_mul_le_mul_left (e.trans (le_of_not_ge small)) ps
    obtain ⟨w,c,k⟩ := b (localAction cl) (by rwa [Fintype.card_coe]) (local_sc cl sc) v
    rw [Cerny110.local_rank,Cerny110.local_rank,Fintype.card_coe] at k
    rw [Fintype.card_coe] at c
    have l : S.card ≤ n := card_le_univ _
    obtain ⟨x,ix⟩ := card_pos.mp ((ps.trans_le low).trans_le m)
    have f := card_pos.mpr ⟨_,run_mem ix δ v⟩
    refine ⟨w,c.trans ?_,?_⟩
    · rw [pow_succ',sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul l l)
    omega
  obtain ⟨w,c,k⟩ := combine_third (Nat.mul_le_mul_right n sn) localCost (S:=univ)
    (fun _ ↦ subset_univ _)
  rw [card_univ] at c k
  exact ⟨w,by rw [show Fintype.card Q ^ 3 = n*(n*n) by unfold n; ring];exact c,k⟩

theorem target_third (s : ℕ) (ps : 0 < s) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ {Q : Type u₁} {A : Type u₂} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q), N ≤ Fintype.card Q → ∀ r : ℕ, (∃ v, (out δ v).card ≤ r) →
      ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧
        (out δ w).card ≤ r + (Fintype.card Q-r-2)/3 := by
  obtain ⟨N,ng,b⟩ := partial_third.{u₁,u₂} s ps
  refine ⟨N,ng,?_⟩
  rintro Q A _ _ δ big r ⟨v,iv⟩
  obtain ⟨w,c,a⟩ := b δ big v
  exact ⟨w,c,by omega⟩

/-- Uniform quantifiers in the alphabet, transition maps and number of states. -/
theorem sync_third (s : ℕ) (ps : 0 < s) :
    ∃ N : ℕ, ∀ {Q : Type u₁} {A : Type u₂} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q), N ≤ Fintype.card Q → (∃ v, (out δ v).card ≤ 1) →
      ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧
        (out δ w).card ≤ Fintype.card Q/3 := by
  obtain ⟨N,ng,b⟩ := target_third.{u₁,u₂} s ps
  refine ⟨N,?_⟩
  intro Q A _ _ δ big possible
  obtain ⟨w,c,a⟩ := b δ big 1 possible
  exact ⟨w,c,by omega⟩

#print axioms target_third
#print axioms sync_third

end Cerny157
