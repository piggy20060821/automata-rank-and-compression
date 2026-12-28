/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Threshold184

/-!
# Completing every marginal at a common cost
-/

@[expose] public section

noncomputable section

namespace Cerny184

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149
open scoped Classical

open Cerny174 Cerny174.Events

namespace Fill
universe uQ uA
variable {Q : Type uQ} {A : Type uA} {I : Type uQ}
    [Fintype Q] [DecidableEq Q] [Fintype I] {δ : A → Q → Q}
    {f g h G w : Q → ℝ} {p : I → ℝ} {W : I → List A}
    {u v : List A} {L T k j : ℕ} {d b c B a γ θ ρ ε : ℝ} {x : Q}
    {X R S : Finset Q} {Y : I → Finset Q}
    {J : Type uQ} [Fintype J] {q : J → ℝ} {Z : J → Finset Q}

/-- The random subsets need not themselves be full images. The parameter
controls expected loss under each word, with no additive preparation cost. -/
def Flat (δ : A → Q → Q) (R : Finset Q) (a θ : ℝ) : Prop :=
  ∃ (J : Type uQ) (_ : Fintype J) (q : J → ℝ) (Z : J → Finset Q),
    Law q ∧ (∀ i, Z i ⊆ R) ∧ (∀ x ∈ R, hit q Z x = a) ∧ Stable δ q Z θ

omit [Fintype Q] in
theorem restrict_hit (p : I → ℝ) (Y : I → Finset Q) (h : x ∈ R) :
    hit p (fun i ↦ Y i ∩ R) x = hit p Y x := by
  simp only [hit, ones, mem_inter, h, and_true]

theorem flatten (hp : Law p) (ha : 0 ≤ a) (st : Stable δ p Y θ)
    (up : ∀ x ∈ R, a ≤ hit p Y x) : Flat δ R a θ := by
  have le : a • ones R ≤ hit p Y := by
    intro x
    rw [Pi.smul_apply, smul_eq_mul, ones]
    split_ifs with m
    · rw [mul_one]
      exact up x m
    · rw [mul_zero]
      exact hit_nonneg hp Y x
  obtain ⟨J, _, q, Z, hq, eq⟩ := lower_to hp Y (smul_nonneg ha (ones_nonneg R)) le
  refine ⟨I × J, inferInstance, product p q, fun t ↦ (Y t.1 ∩ Z t.2) ∩ R,
    product_law hp hq, fun t ↦ inter_subset_right, ?_, ?_⟩
  · intro x hx
    rw [restrict_hit (product p q) (fun t ↦ Y t.1 ∩ Z t.2) hx, eq]
    simp [ones, hx]
  · exact thin_stable hp hq st fun j ↦ inter_subset_left.trans inter_subset_left

theorem flat_of_min (hp : Law p) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (opt : ∀ u : List A, score δ p Y R a v + θ*v.length ≤ score δ p Y R a u + θ*u.length) :
    Flat δ (go δ R v) a θ := by
  have ge : hit p (mark δ Y v) ≤ profile p (mark δ Y v) (go δ R v) a :=
    fun _ ↦ le_max_left _ _
  obtain ⟨J, _, q, Z, hq, pay⟩ :=
    raise_to hp _ ge (profile_le hp (mark δ Y v) (go δ R v) ha')
  change hit (product p q) (enlarged (mark δ Y v) Z) =
    profile p (mark δ Y v) (go δ R v) a at pay
  apply flatten (Y:=enlarged (mark δ Y v) Z) (product_law hp hq) ha
  · intro w
    rw [avg_sub, ← total]
    change mass (hit (product p q) (enlarged (mark δ Y v) Z)) -
      avg (product p q) (fun i ↦ ((mark δ (enlarged (mark δ Y v) Z) w i).card:ℝ)) ≤ _
    rw [pay, ← total]
    have d : score δ p Y R a (v++w) ≤
        mass (hit (product p q) (mark δ (enlarged (mark δ Y v) Z) w)) := by
      rw [score, mark_comp, go_append]
      exact sum_le_sum fun x _ ↦ enlarge_after hp hq pay δ w x
    have e := opt (v++w)
    rw [List.length_append, Nat.cast_add] at e
    apply le_trans (sub_le_sub le_rfl d)
    change score δ p Y R a v - score δ p Y R a (v++w) ≤ _
    linarith
  · intro x hx
    rw [pay]
    exact profile_ge p _ a hx

/-- The charge is the total initial gap, including any initial multiplicities. -/
theorem complete (hp : Law p) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : 0 ≤ θ)
    (cost : ∀ t : List A, mass (profile p Y R a) -
      avg p (fun i ↦ ((go δ (Y i) t).card:ℝ)) ≤ B + γ*t.length) :
    ∃ v : List A, (θ-γ)*v.length ≤ B ∧ Flat δ (go δ R v) a θ := by
  obtain ⟨v,opt⟩ := minimum δ p Y R a ht
  refine ⟨v, ?_, flat_of_min hp ha ha' opt⟩
  have h := opt []
  rw [score_nil, List.length_nil, Nat.cast_zero, mul_zero, add_zero] at h
  linarith [cost v, below p Y R δ a v]

def shortage (p : I → ℝ) (Y : I → Finset Q) (R : Finset Q) (a : ℝ) :=
  ∑ x ∈ R, max 0 (a-hit p Y x)

theorem score_eq (hp : Law p) (Y : I → Finset Q) (R : Finset Q) (a : ℝ) :
    mass (profile p Y R a) = avg p (fun i ↦ ((Y i).card:ℝ)) + shortage p Y R a := by
  rw [← total, shortage]
  have id : R = univ.filter (fun x ↦ x ∈ R) := by ext x; simp
  conv_rhs =>
    rhs
    arg 1
    rw [id]
  unfold mass
  rw [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ R
  · simp only [profile, ones, h, ite_true, mul_one]
    rcases le_total a (hit p Y x) with m | m
    · rw [max_eq_left m, max_eq_left (sub_nonpos.mpr m), add_zero]
    · rw [max_eq_right m, max_eq_right (sub_nonneg.mpr m)]
      ring
  · simp only [profile, ones, h, ite_false, mul_zero, add_zero, max_eq_left (hit_nonneg hp Y x)]

theorem from_shortage (hp : Law p) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : 0 ≤ θ)
    (cost : ∀ t : List A, avg p (fun i ↦ lost δ t (Y i)) ≤ B + γ*t.length) (R : Finset Q) :
    ∃ v : List A, (θ-γ)*v.length ≤ B + shortage p Y R a ∧ Flat δ (go δ R v) a θ := by
  apply complete hp ha ha' ht
  intro t
  specialize cost t
  simp only [lost,avg_sub] at cost
  rw [score_eq hp]
  linarith

end Fill

end Cerny184
