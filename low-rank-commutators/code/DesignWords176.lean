/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import DesignGap176
public import Cuts124

/-!
# Transporting the design to true words and active suffixes
-/

@[expose] public section

noncomputable section

namespace Cerny176.Design

open Finset Cerny104 Cerny105 Cerny123 Cerny124
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z : List A} {S : Finset (List A)} {p : List A → ℝ} {L : ℕ}
    {a b c h k n t R : ℝ} {f g : Q → ℝ}

/-- A simultaneous estimate for every physical terminal fibre. -/
structure Law (δ : A → Q → Q) (f : Q → ℝ) (S : Finset (List A)) (p : List A → ℝ) : Prop where
  nn : ∀ u ∈ S, 0 ≤ p u
  total : ∑ u ∈ S, p u ≤ 1
  bound : ∀ (w : List A) (y : Q) (u : List A), u ∈ S →
    (act δ (u ++ w) f y - act δ w f y)^2 ≤ 2 * (Fintype.card Q : ℝ) *
      ∑ v ∈ S, p v * (act δ (v ++ w) f y - act δ w f y)^2

theorem exists_law (δ : A → Q → Q) (f : Q → ℝ) (S : Finset (List A))
    (ne : 0 < Fintype.card Q) : ∃ p, Law δ f S p := by
  let b : S → Q → ℝ := fun u ↦ act δ u.val f - f
  obtain ⟨q, hq, sum, hb⟩ := exact_design b ne
  let p : List A → ℝ := fun u ↦ if h : u ∈ S then q ⟨u, h⟩ else 0
  have eq (u : S) : p u.val = q u := dite_eq_left u.property
  refine ⟨p, fun u hu ↦ by simpa [p, hu] using hq ⟨u, hu⟩, ?_, ?_⟩
  · rw [← sum_coe_sort]
    simpa only [eq] using sum
  intro w y u hu
  let x : Q → ℝ := fun z ↦ if run δ w z = y then 1 else 0
  have value (v : S) : x ⬝ᵥ b v = act δ (v.val ++ w) f y - act δ w f y := by
    rw [act_cat, act_apply, act_apply, ← sum_sub_distrib]
    unfold dotProduct
    apply sum_congr rfl
    intro z _
    simp only [x, b, Pi.sub_apply]
    split <;> simp
  rw [← sum_coe_sort]
  simpa only [eq, value] using hb x ⟨u, hu⟩

theorem Law.charge (law : Law δ f S p) (short : ∀ u ∈ S, List.length u ≤ L) :
    (∑ u ∈ S, p u * u.length) ≤ (L : ℝ) := by
  calc
    _ ≤ ∑ u ∈ S, p u * (L : ℝ) := sum_le_sum fun u hu ↦
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (short u hu)) (law.nn _ hu)
    _ = (∑ u ∈ S, p u) * L := (sum_mul ..).symm
    _ ≤ _ := mul_le_of_le_one_left (by positivity) law.total

theorem Law.pay (law : Law δ f S p) (nn : 0 ≤ f) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (J : Varies δ f S h) (w : List A) :
    h^2 * gain δ f w ≤ 8 * (Fintype.card Q : ℝ) * ∑ u ∈ S, p u * waste δ f w u := by
  simp only [gain, waste, mul_sum]
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro y hy
  have a0 : 0 ≤ act δ w f y := act_nonneg δ w nn y
  rcases a0.eq_or_lt with e | a
  · rw [← e, mul_zero, mul_zero]
    exact sum_nonneg fun u hu ↦ mul_nonneg (by positivity)
      (mul_nonneg (law.nn u hu) (gap_nn _ _))
  rw [← mul_sum]
  exact observation law.nn (by positivity) a0 h0 h1 (law.bound w y) (J w y hy a)

omit [DecidableEq Q] in
/-- Finite representatives suffice even if the alphabet is not finite. -/
theorem short_menu (δ : A → Q → Q) (L : ℕ) :
    ∃ S : Finset (List A), (∀ u ∈ S, List.length u ≤ L) ∧
      ∀ u : List A, u.length ≤ L → ∃ v ∈ S, run δ v = run δ u := by
  classical
  let D := {q : Q → Q | ∃ v, List.length v ≤ L ∧ run δ v = q}
  have : Finite D := Set.finite_coe_iff.mpr D.toFinite
  choose start small hs using
    (fun q : D ↦ q.property : ∀ q : D, ∃ v, List.length v ≤ L ∧ run δ v = q.val)
  let S := (Set.finite_range start).toFinset
  refine ⟨S, ?_, fun u hu ↦ ?_⟩
  · intro u h
    obtain ⟨q, rfl⟩ := (Set.finite_range start).mem_toFinset.mp h
    exact small q
  let q : D := ⟨run δ u, u, hu, rfl⟩
  exact ⟨start q, (Set.finite_range start).mem_toFinset.mpr ⟨q, rfl⟩, hs q⟩

#print axioms Law.pay
#print axioms exists_law

end Cerny176.Design
