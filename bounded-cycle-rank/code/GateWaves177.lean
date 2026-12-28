/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Exposure177
public import Span133

/-!
# A single exposed transient branch forces a large weighted reading
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w t : List A} {b : A} {y z p q : Q} {f : Q → ℝ} {h : Q → Q} {P : Finset ℕ}
    {r e x β : ℝ} {L : ℕ}

/-- A binary distinction on an orbit has a witness within n letters. -/
theorem short_test (δ : A → Q → Q) (v : List A) (y : Q)
    (on : ∃ z, run δ v z = y)
    (dist : ∃ t, ¬ (run δ (t++v) p = y ↔ run δ (t++v) q = y)) :
    ∃ t : List A, t.length ≤ Fintype.card Q ∧
      ¬ (run δ (t++v) p = y ↔ run δ (t++v) q = y) := by
  let C (z : Q) : ℝ := if run δ v z = y then 1 else 0
  let M (b : A) : (Q → ℝ) →ₗ[ℝ] (Q → ℝ) :=
    { toFun := fun x z ↦ x (δ b z)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let E : (Q → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f p - f q
      map_add' := fun f g ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun z f ↦ by simp [mul_sub] }
  have F (u : List A) (z : Q) : Cerny133.Witness.act M C u z = C (run δ u z) := by
    induction u generalizing z with
    | nil => rfl
    | cons a u ih => exact ih (δ a z)
  have R (u : List A) : (E (Cerny133.Witness.act M C u) = 0) ↔
      (run δ (u++v) p = y ↔ run δ (u++v) q = y) := by
    change (Cerny133.Witness.act M C u p - Cerny133.Witness.act M C u q = 0) ↔ _
    rw [F, F, run_cat]
    by_cases hp : run δ v (run δ u p) = y <;> by_cases hq : run δ v (run δ u q) = y <;>
      simp [C,hp,hq]
  obtain ⟨z,hz⟩ := on
  have ne : C ≠ 0 := by
    intro eq
    have contradiction := congrFun eq z
    simp [C,hz] at contradiction
  obtain ⟨u,hu⟩ := dist
  obtain ⟨t,ht,wt⟩ := Cerny133.Witness.short_witness M C ne (Fintype.card Q)
    (by rw [Module.finrank_pi]; omega) E u (mt (R u).mp hu)
  exact ⟨t,ht,mt (R t).mpr wt⟩

/-- The pressure of observed differences can be tested after one specified exposure. -/
theorem gate_dist (c : Cerny125.Gate δ w b P p q) (sc : TransitiveAction δ)
    (nn : 0 ≤ f) (pb : 0 ≤ β) (mass_floor : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x r e) (hr : 0 < r) (hu : r < 1)
    (on : ∃ z, run δ v z = y)
    (dist : ∃ t, ¬ (run δ (t++v) p = y ↔ run δ (t++v) q = y)) :
    β^2 * (1-r^2) * (r^(2*(∑ d ∈ P,d) + 2*Fintype.card Q + w.length))^2 ≤ 4*e^2 := by
  obtain ⟨t,lt,split⟩ := short_test δ v y on dist
  let H (z : Q) := if run δ w z = p then q else run δ w z
  have cop : Copies δ w b P H := by
    refine ⟨c.positive,fun i ↦ ?_,fun i ↦ ?_⟩
    · unfold H
      split
      next e => rw [e,c.join]
      rfl
    · unfold H
      split
      · exact c.onCycle
      next a => exact c.rest i a
  rw [two_mul (Fintype.card Q), ← Nat.add_assoc]
  apply cop.detect sc nn pb mass_floor s hr hu lt
  obtain ⟨i,hi⟩ := c.hit
  by_cases hp : run δ (t++v) p = y
  · have hq : run δ (t++v) q ≠ y := fun hq ↦ split (iff_of_true hp hq)
    right
    refine ⟨fun j hj ↦ ?_,i,by rwa [hi],by simpa only [H,hi,ite_true] using hq⟩
    by_cases he : run δ w j = p
    · rwa [he]
    simpa only [H,ite_eq_right he] using hj
  · have hq : run δ (t++v) q = y := by
      by_contra neg
      exact split (iff_of_false hp neg)
    left
    refine ⟨fun j hj ↦ ?_,i,by simpa only [H,hi,ite_true] using hq,by rwa [hi]⟩
    unfold H
    split
    · exact hq
    exact hj

/-- One gate, a transitive action and a connected pair orbit suffice for
every nonconstant reading, irrespective of the number of distinct periods. -/
theorem gate (c : Cerny125.Gate δ w b P p q) (sc : TransitiveAction δ)
    (edges : Links δ p q) (nn : 0 ≤ f) (pb : 0 ≤ β)
    (mass_floor : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x r e) (hr : 0 < r) (hu : r < 1)
    (on : ∃ z, run δ v z = y) (off : ∃ z, run δ v z ≠ y) :
    β^2 * (1-r^2) * (r^(2*(∑ d ∈ P,d) + 2*Fintype.card Q + w.length))^2 ≤ 4*e^2 := by
  apply gate_dist c sc nn pb mass_floor s hr hu on
  obtain ⟨t,ht⟩ := edges (fun z ↦ run δ v z = y) on off
  exact ⟨t,by rwa [run_cat]⟩

#print axioms short_test
#print axioms gate_dist
#print axioms gate

end Cerny177.Waves
