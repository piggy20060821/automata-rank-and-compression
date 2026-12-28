/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Selector193

/-!
# A common finite set of prefixes forces every small test to change
-/

@[expose] public section

noncomputable section

namespace Cerny193

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Activity

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two Cerny149 Cerny150
variable {I J : Type*} [Fintype I] [Fintype J]

theorem detectors (sc : TransitiveAction δ) (z : List A) (pk : 0<k)
    (target : (out δ z).card*k < Fintype.card Q) :
    ∃ D : Finset (List A), D.card ≤ Fintype.card Q ∧
      (∀ b ∈ D, b.length ≤ Fintype.card Q) ∧ ∀ S : Finset Q,
      (∀ b ∈ D, k ≤ (inv δ S b).card) → ∃ b ∈ D, k < (inv δ S b).card := by
  let n := Fintype.card Q
  have pn : 0 < n := Nat.zero_lt_of_lt target
  have nn : 0 < (n:ℝ) := by exact_mod_cast pn
  let f : Q → ℝ := fun _ ↦ (n:ℝ)⁻¹
  have prob : mass f = 1 := by
    rw [mass]
    simp only [f,sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ nn.ne'
  obtain ⟨D,small,short,span⟩ := select_rows δ f
  refine ⟨D,small,short,fun S low ↦ ?_⟩
  by_contra! fail
  let a := (k:ℝ) / n
  let g : (Q → ℝ) →ₗ[ℝ] ℝ := test S - a • total
  have zero (b) (hb : b ∈ D) : act δ b f ∈ LinearMap.ker g := by
    have eq := Nat.le_antisymm (low b hb) (fail b hb)
    apply LinearMap.mem_ker.mpr
    simp only [g,LinearMap.sub_apply,LinearMap.smul_apply,eval_total,mass_act,prob,
      smul_eq_mul,mul_one,sub_eq_zero,eval_act,value_sum,f,sum_const,nsmul_eq_mul]
    rw [show univ.filter (fun x ↦ run δ b x ∈ S) = inv δ S b from rfl,← eq]
    exact (div_eq_mul_inv _ _).symm
  have eq (w) : test S (act δ w f) = a := by
    have v := LinearMap.mem_ker.mp (span _ zero w)
    simpa only [g,LinearMap.sub_apply,LinearMap.smul_apply,eval_total,mass_act,prob,
      smul_eq_mul,mul_one,sub_eq_zero] using v
  have cap := rank_from_test sc (fun _ ↦ inv_nonneg.mpr nn.le) prob
    (show 0 < a by unfold a; positivity) eq z
  change 1 ≤ ((out δ z).card:ℝ) * ((k:ℝ)/n) at cap
  rw [← mul_div_assoc, le_div_iff₀ nn,one_mul] at cap
  exact (not_le_of_gt target) (by exact_mod_cast cap)
#print axioms detectors

end Activity

end Cerny193
