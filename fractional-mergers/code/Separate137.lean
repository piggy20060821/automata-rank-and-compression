/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Simplex137

/-!
# A mixture for all feasible directions
-/

@[expose] public section

noncomputable section

namespace Cerny137

open Finset Cerny123 Filter Topology

variable {I Q : Type*} [Fintype I] [Fintype Q] {p : I → ℝ} {u v : ℝ}

def defect (b x : ℝ) := if b = 0 then max x 0 else x

theorem defect_step (b x y : ℝ) :
    defect b (x+y) ^ 2 ≤ defect b x ^ 2 + 2*defect b x*y + y^2 := by
  by_cases a : b = 0
  · simp only [defect,a,↓reduceIte]
    rcases le_total 0 x with l|l
    · rw [max_eq_left l]
      rcases le_total 0 (x+y) with r|r
      · rw [max_eq_left r]; linarith
      rw [max_eq_right r]; nlinarith [sq_nonneg (x+y)]
    rw [max_eq_right l]
    rcases le_total 0 (x+y) with r|r
    · rw [max_eq_left r]
      nlinarith
    rw [max_eq_right r]
    nlinarith
  simp only [defect,a,↓reduceIte]
  linarith

theorem defect_proj (b x : ℝ) : defect b x * x = defect b x ^ 2 := by
  unfold defect
  split
  · rcases le_total 0 x with l|l
    · rw [max_eq_left l,sq]
    rw [max_eq_right l]; ring
  ring

def loss (f : Q → ℝ) (R : Q → I → ℝ) (p : I → ℝ) :=
  ∑ x, defect (f x) (avg p (R x)) ^ 2

theorem loss_min (i : I) (f : Q → ℝ) (R : Q → I → ℝ) :
    ∃ p, Law p ∧ ∀ p', Law p' → loss f R p ≤ loss f R p' := by
  classical
  have c : Continuous (loss f R) := by
    apply continuous_finsetSum
    intro x _
    have a : Continuous (fun p ↦ avg p (R x)) :=
      continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const
    by_cases e : f x = 0
    · simp only [defect,e,↓reduceIte]
      exact (a.max continuous_const).pow 2
    simp only [defect,e,↓reduceIte]
    exact a.pow 2
  obtain ⟨p,h,m⟩ := compact_law.exists_isMinOn ⟨point i,point_law i⟩ c.continuousOn
  exact ⟨p,h,fun _ a ↦ m a⟩

theorem no_decrease {b d : ℝ} (h : ∀ t, 0 < t → t ≤ 1 → 0 ≤ t*b + t^2*d) : 0 ≤ b := by
  by_contra! neg
  have k := quadratic_gain (a:=0) (b:=-b) (t:=0) (d:=d)
    (Or.inr ⟨rfl,neg_pos.mpr neg⟩)
  have m : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    (gt_mem_nhds zero_lt_one : Set.Iio (1:ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds
  have a : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨t,s,j,e⟩ := (a.and (m.and k)).exists
  linarith [h t s j.le]

theorem separate (f : Q → ℝ) (R : Q → I → ℝ)
    (reply : ∀ d : Q → ℝ, (∀ x, f x = 0 → 0 ≤ d x) → ∃ i, ∑ x, d x * R x i ≤ 0) :
    ∃ p, Law p ∧ ∀ x, avg p (R x) ≤ 0 ∧ (f x ≠ 0 → avg p (R x) = 0) := by
  classical
  obtain ⟨j,_⟩ := reply 0 (by simp)
  obtain ⟨p,h,m⟩ := loss_min j f R
  let d (x : Q) := defect (f x) (avg p (R x))
  have a (x : Q) (e : f x = 0) : 0 ≤ d x := by simp [d,defect,e]
  obtain ⟨i,hi⟩ := reply d a
  let v (x : Q) := R x i - avg p (R x)
  have k : 0 ≤ ∑ x, (2 * d x * v x) := by
    apply no_decrease (d:=∑ x, v x ^ 2)
    intro t b c
    have l := m _ (h.line i b.le c)
    have e : loss f R (line p i t) ≤ loss f R p + t*(∑ x, 2*d x*v x) + t^2*(∑ x, v x ^ 2) := by
      simp only [loss,avg_line,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro x _
      apply (defect_step _ _ (t*v x)).trans
      simp only [d]
      exact le_of_eq (by ring)
    linarith
  have ez : (∑ x, d x ^ 2) ≤ 0 := by
    have eq : (∑ x, 2 * d x * v x) = 2 * (∑ x, d x * R x i) - 2 * (∑ x, d x ^ 2) := by
      simp only [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      have r : d x * avg p (R x) = d x ^ 2 := defect_proj _ _
      unfold v
      linarith
    linarith
  refine ⟨p,h,fun x ↦ ?_⟩
  have q := (single_le_sum (f:=fun y ↦ d y ^ 2) (fun y _ ↦ sq_nonneg _) (mem_univ x)).trans ez
  have e : d x = 0 := by nlinarith
  by_cases b : f x = 0
  · simp only [d,defect,b,↓reduceIte] at e
    exact ⟨(le_max_left _ _).trans_eq e,fun n ↦ (n b).elim⟩
  simp only [d,defect,b,↓reduceIte] at e
  exact ⟨e.le,fun _ ↦ e⟩

#print axioms separate

end Cerny137
