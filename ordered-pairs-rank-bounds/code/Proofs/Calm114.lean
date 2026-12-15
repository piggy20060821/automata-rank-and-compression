/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Inside114
public import Common110

/-!
# One common short word and all calm times on its image
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

/-- An additive rank reserve for up to three copies of a short word
and one ordinary state path. -/
structure Stable (δ : A → Q → Q) [Fintype Q] (v : List A) (e : ℕ) : Prop where
  sc : TransitiveAction δ
  rank : ∀ w : List A, w.length ≤ 3*v.length + Fintype.card Q →
    (out δ v).card ≤ (out δ w).card + e

variable [Fintype Q]

theorem select_word (sc : TransitiveAction δ) (pos : 0 < Fintype.card Q)
    (enough : Fintype.card Q ≤ j*(e+1)) :
    ∃ v : List A, v.length ≤ 4^j*Fintype.card Q ∧ Stable δ v e := by
  by_contra bad
  have more (i : ℕ) (le : i ≤ j) : ∃ v : List A, v.length ≤ 4^i*Fintype.card Q ∧
      (out δ v).card + i*(e+1) ≤ Fintype.card Q := by
    induction i with
    | zero => exact ⟨[],by simp,by simp [out]⟩
    | succ i ih =>
      obtain ⟨v,cost,old⟩ := ih (by omega)
      have early := Nat.mul_le_mul_right (Fintype.card Q)
        (Nat.pow_le_pow_right (n:=4) (by decide) (show i ≤ j by omega))
      have no : ¬∀ w : List A, w.length ≤ 3*v.length+Fintype.card Q →
          (out δ v).card ≤ (out δ w).card + e :=
        fun h ↦ bad ⟨v,cost.trans early,sc,h⟩
      push Not at no
      obtain ⟨w,price,gain⟩ := no
      have one : Fintype.card Q ≤ 4^i*Fintype.card Q :=
        Nat.le_mul_of_pos_left _ (by positivity)
      refine ⟨w,?_,by rw [Nat.succ_mul]; omega⟩
      rw [pow_succ,mul_comm (4^i),mul_assoc]
      omega
  obtain ⟨w,_,d⟩ := more j le_rfl
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  have nz : 0 < (out δ w).card := card_pos.mpr ⟨_,run_mem (mem_univ x) ..⟩
  omega

/-- Fixed delay used for pulling back all the labels. -/
def width (Q : Type*) [Fintype Q] (v : List A) := 2*v.length + Fintype.card Q

def Calm (δ : A → Q → Q) (v : List A) (e t : ℕ) :=
  width Q v ≤ t ∧ peak δ (out δ v) t ≤ peak δ (out δ v) (t-width Q v) + e

instance (δ : A → Q → Q) (v : List A) (e t : ℕ) : Decidable (Calm δ v e t) := by
  unfold Calm
  infer_instance

private theorem moving_sum (f : ℕ → ℕ) (bound : ∀ i, f i ≤ n) (B L : ℕ) :
    (∑ t ∈ range L, f t) ≤ (∑ t ∈ range L, f (t-B)) + B*n := by
  have equal : (∑ i ∈ range L, f i) = ∑ i ∈ range L, f (B+i-B) := by simp
  have inc : (∑ t ∈ range L, f t) ≤ ∑ t ∈ range (L+B), f (t-B) := by
    rw [Nat.add_comm L B,sum_range_add,equal]
    exact Nat.le_add_left _ _
  rw [sum_range_add] at inc
  have last : (∑ i ∈ range B, f (L+i-B)) ≤ B*n := by
    simpa using sum_le_card_nsmul (range B) (fun i ↦ f (L+i-B)) n (fun i _ ↦ bound _)
  omega

theorem calm_exceptions (δ : A → Q → Q) (v : List A)
    (enough : Fintype.card Q ≤ j*(e+1)) (L : ℕ) :
    ((range L).filter fun t ↦ ¬Calm δ v e t).card ≤ width Q v * (j+1) := by
  let B := width Q v
  let f := peak δ (out δ v)
  let H := (range L).filter fun t ↦ f (t-B) + e < f t
  have cap (t : ℕ) : f t ≤ Fintype.card Q := (peak_cap ..).trans (card_le_univ _)
  have delta : H.card*(e+1) + (∑ t ∈ range L, f (t-B)) ≤ ∑ t ∈ range L, f t := by
    have eq : H.card * (e+1) = ∑ _ ∈ H, (e+1) := by simp
    rw [eq]
    unfold H
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro t _
    split
    · omega
    simpa using peak_mono δ (out δ v) (Nat.sub_le t B)
  have capH : H.card ≤ B*j := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<e+1 by omega)
    have hz := Nat.mul_le_mul_left B enough
    rw [← mul_assoc] at hz
    have := moving_sum f cap B L
    omega
  have incl : ((range L).filter fun t ↦ ¬Calm δ v e t) ⊆ H ∪ range B := by
    intro t mt
    obtain ⟨m,no⟩ := mem_filter.mp mt
    by_cases b : B ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨m,lt_of_not_ge fun g ↦ no ⟨b,g⟩⟩)
    exact mem_union_right _ (mem_range.mpr (by omega))
  have z := (card_le_card incl).trans (card_union_le ..)
  rw [card_range] at z
  change _ ≤ B*(j+1)
  rw [Nat.mul_succ]
  omega

end Cerny114
