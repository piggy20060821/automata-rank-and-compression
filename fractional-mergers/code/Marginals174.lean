/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Blend174

/-!
# Retaining almost every point of an actual frame
-/

@[expose] public section

noncomputable section

namespace Cerny174.Events

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P X R S C D : Finset Q} {x y z : Q} {p u v w : List A} {n k h j L B T e : ℕ}
    {ρ γ θ ε a b : ℝ} {I : Type*} [Fintype I] {π : I → ℝ} {W : I → List A}
    {Y : I → Finset Q}

omit [Fintype Q] [DecidableEq Q] in
/-- A cut inequality implies the total positive part bound. -/
theorem pos_total {f : Q → ℝ} (cuts : ∀ S ⊆ R, ∑ x ∈ S, f x ≤ ε) :
    ∑ x ∈ R, max 0 (f x) ≤ ε := by
  let S := R.filter fun x ↦ 0 < f x
  have t (x : Q) : max 0 (f x) = if 0 < f x then f x else 0 := by
    split <;> first | exact max_eq_right (by linarith) | exact max_eq_left (by linarith)
  simp only [t,← sum_filter]
  exact cuts S (filter_subset ..)

omit [Fintype Q] in
theorem hit_le_one (hp : Law π) (Y : I → Finset Q) (x : Q) : hit π Y x ≤ 1 := by
  refine (hp.mono (r := fun i ↦ ones (Y i) x) (s := fun _ ↦ 1) ?_).trans_eq (hp.constant _)
  intro i
  unfold ones
  split <;> simp

/-- Equation (5), retaining the same probability law for all columns. -/
theorem Blend.deficit (b : Blend δ π W P X p ρ ε L)
    (keep : ∀ w : List A, w.length ≤ L → P.card ≤ (go δ P (w++p)).card + e)
    (hard : Hard δ X γ) (pos : 0 ≤ γ) (v : List A) :
    ∑ x ∈ go δ P v, max 0 (1 - ρ * hit π (fun i ↦ go δ X ((W i ++ p) ++ v)) x)
      ≤ e + ε + ρ * (γ * ((L : ℝ) + p.length + v.length)) := by
  apply pos_total
  intro S sub
  have le := go_le δ (sources δ P v S) v
  rw [on_sources,inter_eq_left.mpr sub] at le
  have q := (Nat.cast_le.mpr le :
    (S.card : ℝ) ≤ (sources δ P v S).card).trans (b.transport keep hard pos v S)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
  linarith only [q]

omit [Fintype Q] in
theorem discard {f : Q → ℝ}
    (cost : ∑ x ∈ R, max 0 (1 - ρ * f x) ≤ ε) (pos : 0 ≤ ρ) (a : ℝ) :
    ∃ S ⊆ R, (1-ρ*a) * (R \ S).card ≤ ε ∧ ∀ x ∈ S, a ≤ f x := by
  let S := R.filter (fun x ↦ a ≤ f x)
  refine ⟨S,filter_subset ..,?_,fun _ hx ↦ (mem_filter.mp hx).2⟩
  have z := sum_le_sum (s := R \ S) (f := fun _ ↦ 1-ρ*a)
    (g := fun x ↦ max 0 (1-ρ*f x)) fun x hx ↦ by
      obtain ⟨mx,nx⟩ := mem_sdiff.mp hx
      have h := le_of_not_ge (show ¬ a ≤ f x from fun q ↦ nx (mem_filter.mpr ⟨mx,q⟩))
      exact le_max_of_le_right (sub_le_sub_left (mul_le_mul_of_nonneg_left h pos) _)
  rw [sum_const,nsmul_eq_mul,mul_comm] at z
  refine z.trans ((sum_le_sum_of_subset_of_nonneg (sdiff_subset) ?_).trans cost)
  exact fun _ _ _ ↦ le_max_left _ _

/-- One actual suffix and one law of physical sets. No sampling choice depends on the
subsequent words or on the cut at which the coverage is tested. -/
theorem Blend.retain (b : Blend δ π W P X p ρ ε L)
    (keep : ∀ w : List A, w.length ≤ L → P.card ≤ (go δ P (w++p)).card + e)
    (hard : Hard δ X γ) (pos : 0 ≤ γ) (up : γ < θ) (a : ℝ) :
    ∃ v : List A, (θ-γ)*v.length ≤ γ*(L+p.length : ℕ) ∧
      Stable δ π (fun i ↦ go δ X ((W i ++ p) ++ v)) θ ∧
      ∃ S ⊆ go δ P v, (1-ρ*a) * (go δ P v \ S).card ≤
          e + ε + ρ * (γ * ((L : ℝ) + p.length + v.length)) ∧
        ∀ x ∈ S, a ≤ hit π (fun i ↦ go δ X ((W i ++ p) ++ v)) x := by
  have cost (i : I) : (W i ++ p).length ≤ L+p.length := by
    rw [List.length_append]
    exact Nat.add_le_add_right (b.cost i) _
  obtain ⟨v,q,st⟩ := after (W := fun i ↦ W i ++ p) b.law cost hard pos up
  exact ⟨v,q,st,discard (b.deficit keep hard pos v) b.pos a⟩

#print axioms Blend.deficit
#print axioms Blend.retain

end Cerny174.Events
