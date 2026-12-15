/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# An ordered second moment for arbitrary finite sets
-/

@[expose] public section

noncomputable section

namespace Cerny115

open Finset

variable {Q : Type*} [DecidableEq Q] {N : ℕ → Finset Q}
    {I J : Finset ℕ} {Y : Finset Q} {x : Q} {i h k d n a m r l z e : ℕ}

def past (I : Finset ℕ) (i : ℕ) := I.filter fun j ↦ j < i

theorem mem_past : h ∈ past I i ↔ h ∈ I ∧ h < i := mem_filter

/-- Split an ordered sum into diagonal and two equal strict triangles. -/
theorem triangular (I : Finset ℕ) (f : ℕ → ℕ → ℕ) (symm : ∀ i j, f i j = f j i) :
    (∑ i ∈ I, ∑ j ∈ I, f i j) =
      ∑ i ∈ I, (f i i + 2 * (∑ j ∈ past I i, f i j)) := by
  have row (i : ℕ) (hi : i ∈ I) : (∑ j ∈ I, f i j) =
      f i i + (∑ j ∈ past I i, f i j) + (∑ j ∈ I, if i < j then f j i else 0) := by
    have diag : f i i = ∑ j ∈ I, if i=j then f i j else 0 := by simp [hi]
    rw [diag,past,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with lt|eq|gt
    · simp [lt,lt.ne,lt.asymm,symm i j]
    · simp [eq]
    simp [gt,gt.ne',gt.asymm]
  rw [sum_congr rfl row,sum_add_distrib,sum_comm (s:=I) (t:=I)
    (f:=fun i j ↦ if i < j then f j i else 0),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [past,sum_filter]
  ring

theorem past_count (I : Finset ℕ) :
    I.card * I.card = ∑ i ∈ I, (1 + 2*(past I i).card) := by
  simpa using triangular I (fun _ _ ↦ 1) (fun _ _ ↦ rfl)

def volume (I : Finset ℕ) (N : ℕ → Finset Q) := ∑ i ∈ I, (N i).card

private theorem sum_count (h : ∀ i ∈ I, N i ⊆ Y) :
    volume I N = ∑ x ∈ Y, ∑ i ∈ I, if x ∈ N i then 1 else 0 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp only [sum_boole,Nat.cast_id]
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨fun a ↦ ⟨h i hi a,a⟩,And.right⟩

private theorem second (h : ∀ i ∈ I, N i ⊆ Y) :
    (∑ x ∈ Y, (∑ i ∈ I, if x ∈ N i then 1 else 0)^2) =
      ∑ i ∈ I, ∑ j ∈ I, (N i ∩ N j).card := by
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have a : (N i ∩ N j) ⊆ Y := inter_subset_left.trans (h i hi)
  rw [card_eq_sum_ones,← inter_eq_right.mpr a,← sum_ite_mem]
  apply sum_congr rfl
  intro x _
  by_cases b : x ∈ N i <;> by_cases c : x ∈ N j <;> simp [b,c]

theorem moment (h : ∀ i ∈ I, N i ⊆ Y) :
    volume I N ^ 2 ≤ Y.card * ∑ i ∈ I,
      ((N i).card + 2*(∑ j ∈ past I i, (N i ∩ N j).card)) := by
  have c := sum_mul_sq_le_sq_mul_sq Y (fun _ ↦ (1:ℕ)) (fun x ↦ ∑ i ∈ I, if x ∈ N i then 1 else 0)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at c
  rw [← sum_count h,second h,triangular I (fun i j ↦ (N i ∩ N j).card)
    (fun i j ↦ congrArg card (inter_comm ..))] at c
  simpa using c

/-- How many events are possible when the supply of old partners grows
linearly but intersections with old sets have a common local allowance? -/
theorem sparse_events (sub : ∀ i ∈ I, N i ⊆ Y)
    (grow : ∀ i ∈ I, (past I i).card ≤ (N i).card + (2*e+1))
    (overlap : ∀ i ∈ I, (∑ h ∈ past I i, (N i ∩ N h).card) ≤
      z*(N i).card + 11*(e+1)*n) :
    I.card * I.card ≤ 2*volume I N + (4*e+3)*I.card ∧
    volume I N ^ 2 ≤ Y.card*((1+2*z)*volume I N + 22*(e+1)*n*I.card) := by
  constructor
  · rw [past_count I]
    have sub' : (∑ i ∈ I, (1 + 2*(past I i).card)) ≤
        ∑ i ∈ I, (2*(N i).card + (4*e+3)) := by
      apply sum_le_sum
      intro i hi
      have := grow i hi
      omega
    apply sub'.trans
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,volume]
    exact le_of_eq (by ring)
  apply (moment sub).trans
  apply Nat.mul_le_mul_left
  have sub' : (∑ i ∈ I, ((N i).card + 2*(∑ j ∈ past I i, (N i ∩ N j).card))) ≤
      ∑ i ∈ I, ((1+2*z)*(N i).card + 22*(e+1)*n) := by
    apply sum_le_sum
    intro i hi
    linarith [overlap i hi]
  apply sub'.trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,volume]
  exact le_of_eq (by ring)

/-- An all-integer bound. No square or cube root choices are implicit. -/
theorem from_moments (lower : m*m ≤ 2*a + (4*e+3)*m)
    (upper : a^2 ≤ r*((1+2*z)*a+22*(e+1)*n*m))
    (small : (1+z)*r ≤ k*k) (cube : (e+1)*n*n ≤ k*k*k)
    (size : r ≤ n) (ok : e+1 ≤ k) : m ≤ 10*k := by
  by_contra! large
  have mp : 0 < m := by omega
  have grow : m*m ≤ 4*a := by
    have u := Nat.mul_le_mul_right m (show 2*(4*e+3) ≤ m by omega)
    linarith
  have tiny : 2*r*(1+2*z) ≤ a := by
    have p := Nat.mul_le_mul large.le large.le
    linarith
  have upper' : a*a ≤ 44*k*k*k*m := by
    have v := Nat.mul_le_mul_right a tiny
    have w := Nat.mul_le_mul_right m ((Nat.mul_le_mul_left ((e+1)*n) size).trans cube)
    linarith
  have lim : m*m*m ≤ 704*k*k*k := by
    apply Nat.le_of_mul_le_mul_right _ mp
    linarith [Nat.mul_le_mul grow grow]
  have p := Nat.mul_lt_mul_of_lt_of_lt large large
  linarith [Nat.mul_lt_mul_of_lt_of_lt p large, Nat.zero_le (k*k*k)]

end Cerny115
