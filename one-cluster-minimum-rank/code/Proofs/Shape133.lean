/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Basin133

/-!
# The coefficients on a single cycle from one entry of Cayley–Hamilton
-/

@[expose] public section

noncomputable section

namespace Cerny133

open Finset Function Cerny104 Cerny105 Cerny106 Cerny132 Matrix Polynomial

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {σ : Q → Q} {a : A} {x y z : Q} {t u v w : List A} {S T : Finset Q}
    {r i j k K q e B n m : ℕ}

namespace OneCluster

variable (H : OneCluster σ)
include H

theorem one_hit (hx : x ∈ loopSet σ) (h : i < (loopSet σ).card) (hit : σ^[i] x = y)
    (c : ℕ → ℚ) :
    ∑ k ∈ range (loopSet σ).card, c k * (if σ^[k] x = y then (1:ℚ) else 0) = c i := by
  rw [sum_eq_single_of_mem i (mem_range.mpr h)]
  · simp [hit]
  intro k hk ne
  have b : σ^[k] x ≠ y := fun e ↦ ne ((H.unique hx (mem_range.mp hk) h).mp (e.trans hit.symm))
  simp [b]

theorem compare (hz : z ∈ loopSet σ) (x y : Inside σ z)
    (hi : i < (loopSet σ).card) (hj : j < (loopSet σ).card)
    (a : σ^[i] x.val.val = y.val.val) (b : σ^[j] z = y.val.val) :
    (inner σ z).charpoly.coeff i = (inner σ z).charpoly.coeff j := by
  have row := cayley_entry (inner σ z) x y
  rw [inside_size hz] at row
  simp only [inner_power hz,mul_sub,sum_sub_distrib] at row
  rw [H.one_hit x.property hi a,H.one_hit hz hj b] at row
  exact sub_eq_zero.mp row

theorem inner_coeff (hz : z ∈ loopSet σ) (hi : i ≤ Fintype.card (Inside σ z)) :
    (inner σ z).charpoly.coeff i = 1 := by
  have top := (inner σ z).charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim] at top
  rcases hi.eq_or_lt with h|h
  · rwa [h]
  let j := Fintype.card (Inside σ z)
  have e : j+1 = (loopSet σ).card := inside_size hz
  have hi' : i < (loopSet σ).card := by omega
  have hj : j < (loopSet σ).card := by omega
  have off : σ^[j] z ≠ z := by
    intro he
    have b := (H.unique hz hj (show 0 < (loopSet σ).card by omega)).mp he
    omega
  let y : Inside σ z := ⟨⟨σ^[j] z,off⟩,loop_pow hz j⟩
  obtain ⟨u,hu,g⟩ := loop_pre (show y.val.val ∈ loopSet σ from y.property) i
  have uz : u ≠ z := by
    intro eq
    subst u
    have b := (H.unique hz hi' hj).mp g
    omega
  let x : Inside σ z := ⟨⟨u,uz⟩,hu⟩
  exact (H.compare hz x y hi' hj g rfl).trans top

theorem shape (hz : z ∈ loopSet σ) (i : ℕ) (hi : i ≤ Fintype.card (Idx z)) :
    (transition z σ).charpoly.coeff i =
      if Fintype.card Q - (loopSet σ).card ≤ i then 1 else 0 := by
  rw [split_transition hz,coeff_mul_X_pow']
  split
  · have a := dimension z
    have b := inside_size hz
    exact H.inner_coeff hz (by omega)
  rfl

end OneCluster

end Cerny133
