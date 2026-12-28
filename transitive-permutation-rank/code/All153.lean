/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Earlier153
public import Regions152

/-!
# Subcubic time to halve the rank of an arbitrary synchronizing automaton
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny114 Cerny116

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}
    {Exc : (Q → Q) → Finset Q} {A₀ : Finset ℕ}

theorem part (ps : 2 ≤ s)
    (big : s*limitN s ≤ Fintype.card Q) (v : List A) :
    ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧
      ((out δ w).card ≤ (out δ v).card ∨ 2*(out δ w).card < Fintype.card Q+(out δ v).card) := by
  let n := Fintype.card Q
  have p : 1 ≤ s := by omega
  have h := p.trans ((boost_up p p).trans (show boost s s ≤ limitN s from le_max_left ..))
  have b : s ≤ n := (Nat.le_mul_of_pos_right s h).trans big
  have localCost (S : Finset Q) (cl : Closed δ S) (sc : Inside δ S) :
      Cerny152.PartialCost δ S s (n*n) v := by
    by_cases small : s*S.card ≤ n
    · obtain ⟨w,c,k⟩ := small_price cl small v
      exact ⟨w,c,.inl k⟩
    have e : limitN s ≤ S.card :=
      Nat.le_of_mul_le_mul_left (big.trans (le_of_not_ge small)) p
    obtain ⟨w,c,k⟩ := half (local_sc cl sc) ps (by rwa [Fintype.card_coe]) v
    rw [local_rank,local_rank,Fintype.card_coe] at k
    rw [Fintype.card_coe] at c
    have l : S.card ≤ n := card_le_univ _
    obtain ⟨x,m⟩ := card_pos.mp (h.trans e)
    have a := card_pos.mpr ⟨_,run_mem m δ v⟩
    refine ⟨w,c.trans ?_,by omega⟩
    rw [pow_succ',sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul l l)
  obtain ⟨w,c,k⟩ := Cerny152.combine_part (Nat.mul_le_mul_right n b) localCost (S:=univ)
    (fun _ ↦ subset_univ _)
  rw [card_univ] at c k
  exact ⟨w,by rw [show Fintype.card Q ^ 3 = n*(n*n) by unfold n;ring];exact c,k⟩

theorem partial_target (ps : 2 ≤ s)
    (big : s*limitN s ≤ Fintype.card Q) (possible : ∃ v, (out δ v).card ≤ r) :
    ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧
      (out δ w).card ≤ r + (Fintype.card Q - r - 1)/2 := by
  obtain ⟨v,c⟩ := possible
  obtain ⟨w,b,z⟩ := part (δ:=δ) ps big v
  exact ⟨w,b,by omega⟩

theorem sync_half (ps : 2 ≤ s)
    (big : s*limitN s ≤ Fintype.card Q) (reset : ∃ v, (out δ v).card ≤ 1) :
    ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧ (out δ w).card ≤ Fintype.card Q/2 := by
  have p : 1 ≤ s := by omega
  have h := p.trans ((boost_up p p).trans (show boost s s ≤ limitN s from le_max_left ..))
  have l := (Nat.le_mul_of_pos_right s h).trans big
  obtain ⟨w,b,z⟩ := partial_target ps big reset
  exact ⟨w,b,by omega⟩

#print axioms partial_target
#print axioms sync_half

end Cerny153
