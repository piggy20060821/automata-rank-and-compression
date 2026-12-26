/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Trials123

/-!
# A finite separation argument by minimizing the squared violation
-/

@[expose] public section

noncomputable section

namespace Cerny137

open Finset Cerny123 Filter Topology

variable {I Q : Type*} [Fintype I] [Fintype Q] {p : I → ℝ} {u v : ℝ}

/-- Finite probability weights. -/
def Law (p : I → ℝ) : Prop := 0 ≤ p ∧ ∑ i, p i = 1

def avg (p : I → ℝ) (r : I → ℝ) := ∑ i, p i * r i

theorem Law.constant (h : Law p) (c : ℝ) : avg p (fun _ ↦ c) = c := by
  rw [avg,← sum_mul,h.2,one_mul]

theorem Law.mono (h : Law p) {r s : I → ℝ} (le : ∀ i, r i ≤ s i) :
    avg p r ≤ avg p s := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le i) (h.1 i)

theorem avg_sub (p r s : I → ℝ) :
    avg p (fun i ↦ r i - s i) = avg p r - avg p s := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_add (p r s : I → ℝ) :
    avg p (fun i ↦ r i + s i) = avg p r + avg p s := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_mul (p r : I → ℝ) (c : ℝ) :
    avg p (fun i ↦ c * r i) = c * avg p r := by
  simp only [avg,mul_sum,mul_left_comm c]

theorem avg_sum (p : I → ℝ) (r : I → Q → ℝ) :
    avg p (fun i ↦ ∑ x, r i x) = ∑ x, avg p (fun i ↦ r i x) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem compact_law : IsCompact {p : I → ℝ | Law p} := by
  have hc : IsClosed {p : I → ℝ | ∑ i, p i = 1} :=
    isClosed_eq (continuous_finsetSum _ (fun i _ ↦ continuous_apply _)) continuous_const
  have eq : {p : I → ℝ | Law p} = Set.Icc 0 1 ∩ {p : I → ℝ | ∑ i, p i = 1} := by
    ext p
    constructor
    · intro h
      change Law p at h
      refine ⟨⟨h.1,fun i ↦ ?_⟩,h.2⟩
      exact (single_le_sum (f:=p) (fun j _ ↦ h.1 j) (mem_univ i)).trans_eq h.2
    intro h
    exact ⟨h.1.1,h.2⟩
  rw [eq]
  exact isCompact_Icc.inter_right hc

variable [DecidableEq I]

def point (i : I) (j : I) : ℝ := if j=i then 1 else 0

theorem point_law (i : I) : Law (point i) := by
  constructor
  · intro j
    simp [point]
    split <;> norm_num
  simp [point]

def line (p : I → ℝ) (i : I) (t : ℝ) (j : I) := (1-t)*p j + t*point i j

theorem Law.line (h : Law p) (i : I) (a : 0 ≤ u) (b : u ≤ 1) :
    Law (Cerny137.line p i u) := by
  constructor
  · intro j
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr b) (h.1 j)) (mul_nonneg a ((point_law i).1 j))
  simp only [Cerny137.line,sum_add_distrib,← mul_sum,h.2,(point_law i).2]
  ring

theorem avg_line (p r : I → ℝ) (i : I) (t : ℝ) :
    avg (line p i t) r = avg p r + t*(r i - avg p r) := by
  have e : avg (point i) r = r i := by simp [avg,point,ite_mul]
  unfold avg at *
  simp only [line,add_mul,mul_assoc,sum_add_distrib,← mul_sum,e]
  ring

end Cerny137
