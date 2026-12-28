/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import FibreMass174

/-!
# Charging many merged packets against the length of one common word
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

omit [Fintype Q] in
theorem loss_mono (δ : A → Q → Q) (X S : Finset Q) (u : List A) :
    ((S ∩ X).card : ℝ) - (go δ (S ∩ X) u).card ≤ X.card - ((go δ X u).card : ℝ) := by
  have sub : go δ X u ⊆ go δ (S ∩ X) u ∪ go δ (X \ S) u := by
    intro x hx
    obtain ⟨z,mz,rfl⟩ := mem_go.mp hx
    by_cases h : z ∈ S
    · exact mem_union_left _ (run_mem (mem_inter.mpr ⟨h,mz⟩) ..)
    exact mem_union_right _ (run_mem (mem_sdiff.mpr ⟨mz,h⟩) ..)
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (go_le ..) _))
  have he := card_sdiff_add_card_inter X S
  rw [inter_comm] at he
  have h : ((S ∩ X).card : ℝ) + (go δ X u).card ≤ X.card + ((go δ (S ∩ X) u).card : ℝ) := by
    exact_mod_cast (show (S ∩ X).card + (go δ X u).card ≤
      X.card + (go δ (S ∩ X) u).card by omega)
  linarith only [h]

omit [Fintype Q] in
theorem Stable.restrict (st : Stable δ π Y θ) (hp : Law π) (S : Finset Q) (u : List A) :
    (∑ x ∈ S, hit π Y x) - avg π (fun i ↦ ((go δ (S ∩ Y i) u).card : ℝ)) ≤ θ*u.length := by
  rw [sum_hit,← avg_sub]
  exact (hp.mono (fun i ↦ loss_mono δ (Y i) S u)).trans (st u)

omit [Fintype Q] in
/-- Equation (6). All the probabilities refer to the same random input set. -/
theorem Stable.losses (st : Stable δ π Y θ) (hp : Law π) (S : Finset Q) (u : List A) :
    ∑ y ∈ go δ S u,
      ((∑ x ∈ S.filter (fun x ↦ run δ u x = y), hit π Y x) -
        hit π (fun i ↦ go δ (S ∩ Y i) u) y) ≤ θ*u.length := by
  have eq (i : I) : go δ S u ∩ go δ (S ∩ Y i) u = go δ (S ∩ Y i) u :=
    inter_eq_right.mpr (go_mono δ inter_subset_left u)
  have tsum : (∑ y ∈ go δ S u,
      ∑ x ∈ S.filter (fun x ↦ run δ u x = y), hit π Y x) = ∑ x ∈ S, hit π Y x :=
    sum_fiberwise_of_maps_to (fun _ hx ↦ run_mem hx δ u) (hit π Y)
  rw [sum_sub_distrib,sum_hit,tsum]
  simp only [eq]
  exact st.restrict hp S u

omit [Fintype Q] in
/-- A useful cut version, allowing any subset of the final outputs to be charged. -/
theorem Stable.charge (st : Stable δ π Y θ) (hp : Law π) (S D : Finset Q) (u : List A) :
    ∑ x ∈ sources δ S u D, hit π Y x ≤ D.card + θ*u.length := by
  have sub (i : I) : go δ (sources δ S u D ∩ Y i) u ⊆ D := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_go.mp hy
    exact (mem_sources.mp (mem_inter.mp hz).1).2
  have m := hp.mono
    (r := fun i ↦ ((go δ (sources δ S u D ∩ Y i) u).card : ℝ))
    (s := fun _ ↦ (D.card : ℝ)) (fun i ↦ Nat.cast_le.mpr (card_le_card (sub i)))
  rw [hp.constant] at m
  linarith only [m,st.restrict hp (sources δ S u D) u]

omit [Fintype Q] in
/-- Total label count, not just the number of oversized fibres. -/
theorem Stable.oversized (st : Stable δ π Y θ) (hp : Law π)
    (lo : ∀ x ∈ S, a ≤ hit π Y x) (k : ℕ) (u : List A) :
    let D := (go δ S u).filter (fun y ↦ k+1 ≤ fibre δ S u y)
    (a - 1/((k:ℝ)+1)) * (sources δ S u D).card ≤ θ*u.length := by
  intro D
  have lift : ((k:ℝ)+1)*D.card ≤ (sources δ S u D).card := by
    rw [← fibre_sum]
    have t := sum_le_sum (s := D) (f := fun _ ↦ (k:ℝ)+1)
      (g := fun y ↦ (fibre δ S u y : ℝ)) fun y hy ↦ by
        exact_mod_cast (show k+1 ≤ fibre δ S u y from (mem_filter.mp hy).2)
    rwa [sum_const,nsmul_eq_mul,mul_comm] at t
  have t := sum_le_sum (s := sources δ S u D) (f := fun _ ↦ a)
    (g := hit π Y) fun x hx ↦ lo x (mem_sources.mp hx).1
  rw [sum_const,nsmul_eq_mul] at t
  have u₀ : (D.card : ℝ) ≤ 1 / ((k : ℝ)+1) * (sources δ S u D).card := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact lift
  linarith only [t,u₀,st.charge hp S D u]

#print axioms Stable.losses
#print axioms Stable.oversized

end Cerny174.Events
