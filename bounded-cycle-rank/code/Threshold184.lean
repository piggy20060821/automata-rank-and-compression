/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import JointSets184

/-!
# Maximal lower bounds on occupancy after a continuation
-/

@[expose] public section

noncomputable section

namespace Cerny184

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149
open scoped Classical

open Cerny174 Cerny174.Events

namespace Fill
universe uQ uA uI
variable {Q : Type uQ} {A : Type uA} {I : Type uI}
    [Fintype Q] [DecidableEq Q] [Fintype I] {δ : A → Q → Q}
    {f g h G w : Q → ℝ} {p : I → ℝ} {W : I → List A}
    {u v : List A} {L T k j : ℕ} {d b c B a γ θ ρ ε : ℝ} {x : Q}
    {X R S : Finset Q} {Y : I → Finset Q}
    {J : Type uQ} [Fintype J] {q : J → ℝ} {Z : J → Finset Q}

def mark (δ : A → Q → Q) (Y : I → Finset Q) (u : List A) (i : I) := go δ (Y i) u

def profile (p : I → ℝ) (Y : I → Finset Q) (R : Finset Q) (a : ℝ) : Q → ℝ :=
  fun x ↦ max (hit p Y x) (a * ones R x)

def score (δ : A → Q → Q) (p : I → ℝ) (Y : I → Finset Q)
    (R : Finset Q) (a : ℝ) (v : List A) : ℝ :=
  mass (profile p (mark δ Y v) (go δ R v) a)

omit [Fintype Q] in
theorem profile_ge (p : I → ℝ) (Y : I → Finset Q) (a : ℝ)
    (hx : x ∈ R) : a ≤ profile p Y R a x := by
  simp [profile, ones, hx]

omit [Fintype Q] in
theorem profile_le (hp : Law p) (Y : I → Finset Q) (R : Finset Q)
    (ha : a ≤ 1) : profile p Y R a ≤ 1 := by
  intro x
  apply max_le (hit_le_one hp Y x)
  unfold ones
  split
  · simpa only [mul_one, Pi.one_apply] using ha
  · simp

omit [Fintype Q] in
theorem hit_run (hp : Law p) (Y : I → Finset Q) (δ : A → Q → Q) (u : List A) (x : Q) :
    hit p Y x ≤ hit p (mark δ Y u) (run δ u x) := by
  apply hp.mono
  intro i
  by_cases h : x ∈ Y i
  · have m : run δ u x ∈ mark δ Y u i := run_mem h .. 
    simp [ones, h, m]
  · rw [ones, ite_eq_right h]
    exact ones_nonneg _ _

omit [Fintype Q] [Fintype I] in
theorem mark_comp (δ : A → Q → Q) (Y : I → Finset Q) (u v : List A) :
    mark δ Y (u++v) = mark δ (mark δ Y u) v := by
  funext i
  rw [mark, go_append]
  rfl

theorem minimum (δ : A → Q → Q) (p : I → ℝ) (Y : I → Finset Q)
    (R : Finset Q) (a : ℝ) (ht : 0 ≤ θ) :
    ∃ v : List A, ∀ u : List A,
      score δ p Y R a v + θ * v.length ≤ score δ p Y R a u + θ * u.length := by
  exact cheapest (fun v ↦ (mark δ Y v, go δ R v))
    (fun t ↦ mass (profile p t.1 t.2 a)) ht

theorem score_nil (δ : A → Q → Q) (p : I → ℝ) (Y : I → Finset Q)
    (R : Finset Q) (a : ℝ) :
    score δ p Y R a [] = mass (profile p Y R a) := by
  have m : mark δ Y [] = Y := funext fun i ↦ go_nil δ (Y i)
  rw [score, m, go_nil]

def enlarged (Y : I → Finset Q) (Z : J → Finset Q) (t : I × J) := Y t.1 ∪ Z t.2

omit [Fintype Q] in
theorem enlarge_after (hp : Law p) (hq : Law q)
    (pay : hit (product p q) (enlarged Y Z) = profile p Y R a)
    (δ : A → Q → Q) (u : List A) :
    profile p (mark δ Y u) (go δ R u) a ≤
      hit (product p q) (mark δ (enlarged Y Z) u) := by
  intro y
  apply max_le
  · rw [hit, hit, nest]
    apply hp.mono
    intro i
    apply le_trans (hq.constant _).ge
    apply hq.mono
    intro j
    by_cases he : y ∈ mark δ Y u i
    · have he' : y ∈ mark δ (enlarged Y Z) u (i,j) :=
        go_mono δ (show Y i ⊆ Y i ∪ Z j from subset_union_left) u he
      simp [ones, he, he']
    · rw [ones, ite_eq_right he]
      exact ones_nonneg _ _
  · by_cases he : y ∈ go δ R u
    · rw [ones, ite_eq_left he, mul_one]
      obtain ⟨x,hx,rfl⟩ := mem_go.mp he
      apply le_trans _ (hit_run (product_law hp hq) _ δ u x)
      rw [pay]
      exact profile_ge p Y a hx
    · rw [ones, ite_eq_right he, mul_zero]
      exact hit_nonneg (product_law hp hq) _ _

theorem below (p : I → ℝ) (Y : I → Finset Q) (R : Finset Q)
    (δ : A → Q → Q) (a : ℝ) (u : List A) :
    avg p (fun i ↦ ((go δ (Y i) u).card:ℝ)) ≤ score δ p Y R a u := by
  change avg p (fun i ↦ ((mark δ Y u i).card:ℝ)) ≤ _
  rw [← total]
  exact sum_le_sum fun x _ ↦ le_max_left _ _

end Fill

end Cerny184
