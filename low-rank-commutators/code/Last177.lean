/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import BoundedWaves177

/-!
# The last observable discrepancy before entering the periodic part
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

open Function

variable {j : ℕ}

def ret (g : Q → Q) := clock g (Fintype.card Q)

omit [DecidableEq Q] in
theorem ret_comm (g : Q → Q) (i : ℕ) (z : Q) : g^[i] (ret g z) = ret g (g^[i] z) := by
  unfold ret clock
  rw [← iterate_mul, ← iterate_add_apply, Nat.add_comm, iterate_add_apply]

omit [DecidableEq Q] in
theorem ret_periodic (g : Q → Q) (z : Q) : ret g z ∈ periodicPts g :=
  clock_periodic (B := univ) (fun i hi ↦ (hi (mem_univ i)).elim) (le_of_eq card_univ) z

omit [DecidableEq Q] in
theorem ret_early (g : Q → Q) (z : Q) : g^[Fintype.card Q] (ret g z) = g^[Fintype.card Q] z :=
  clock_agrees (B := univ) (fun i hi ↦ (hi (mem_univ i)).elim) (le_of_eq card_univ) z

omit [DecidableEq Q] in
theorem ret_range (g : Q → Q) (z : Q) : ∃ i, ret g z = g i := by
  obtain ⟨a,ha⟩ := clock_in_range g (Fintype.card Q) z
  have pos := Fintype.card_pos_iff.mpr ⟨z⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change ∃ i, clock g (Fintype.card Q) z = g i
  exact ⟨g^[k] a,ha.trans (by rw [hk,iterate_succ_apply'])⟩

omit [Fintype Q] [DecidableEq Q] in
theorem reps (δ : A → Q → Q) (b : A) (j : ℕ) (z : Q) :
    run δ (List.replicate j b) z = (δ b)^[j] z := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ,run_cons,ih,iterate_succ_apply]

omit [DecidableEq Q] in
theorem last_diff (g : Q → Q) (C : Q → Prop)
    (some_diff : ∃ z, ¬ (C z ↔ C (ret g z))) :
    ∃ j : ℕ, j ≤ Fintype.card Q ∧
      (∃ z, ¬ (C (g^[j] z) ↔ C (g^[j] (ret g z)))) ∧
      ∀ z, C (g^[j] (g z)) ↔ C (g^[j] (ret g (g z))) := by
  let diff (i : ℕ) := ∃ z, ¬ (C (g^[i] z) ↔ C (g^[i] (ret g z)))
  let S := (range (Fintype.card Q+1)).filter diff
  have start : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),some_diff⟩
  let j := S.max' ⟨0,start⟩
  have m := mem_filter.mp (S.max'_mem ⟨0,start⟩)
  have lt : j < Fintype.card Q+1 := mem_range.mp m.1
  have yes : diff j := m.2
  have last : j < Fintype.card Q := by
    by_contra! ne
    obtain ⟨z,hz⟩ := yes
    rw [show j = Fintype.card Q by omega, ret_early] at hz
    exact hz Iff.rfl
  refine ⟨j,last.le,yes,fun z ↦ ?_⟩
  by_contra no
  have leg : g (ret g z) = ret g (g z) := ret_comm g 1 z
  have d : diff (j+1) := by
    refine ⟨z,?_⟩
    rwa [iterate_succ_apply,iterate_succ_apply,leg]
  have le : j+1 ≤ j := le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),d⟩)
  omega

/-- Compare a genuine cut with the periodic projection at the last nonzero shift. -/
structure Gap (δ : A → Q → Q) (b : A) (t v : List A) (y : Q) : Prop where
  some_diff : ∃ z, ¬ (run δ (t++v) z = y ↔ run δ (t++v) (ret (δ b) z) = y)
  same : ∀ z, run δ (t++v) (δ b z) = y ↔
    run δ (t++v) (ret (δ b) (δ b z)) = y

theorem short_gap (visible : ∃ z, run δ v z = y)
    (witness : ∃ z, ∃ t : List A,
      ¬ (run δ (t++v) z = y ↔ run δ (t++v) (ret (δ b) z) = y)) :
    ∃ t : List A, t.length ≤ 2*Fintype.card Q ∧ Gap δ b t v y := by
  obtain ⟨z,hz⟩ := witness
  obtain ⟨t,ht,ne⟩ := short_test δ v y visible hz
  obtain ⟨j,lj,diff,same⟩ := last_diff (δ b) (fun z ↦ run δ (t++v) z = y) ⟨z,ne⟩
  refine ⟨List.replicate j b ++ t,?_,?_⟩
  · rw [List.length_append,List.length_replicate]
    omega
  constructor
  · simpa only [List.append_assoc,run_cat,comp_apply,reps] using diff
  · simpa only [List.append_assoc,run_cat,comp_apply,reps] using same

theorem avoid_gap (live : ∃ z, run δ (t++v) z = y)
    (dark : ∀ z, run δ ([b]++t++v) z ≠ y) :
    ∃ u : List A, u.length ≤ 2*Fintype.card Q ∧ Gap δ b u v y := by
  obtain ⟨z,hz⟩ := live
  refine short_gap ⟨run δ t z, by rwa [run_cat,comp_apply] at hz⟩ ⟨z,t,?_⟩
  obtain ⟨i,hi⟩ := ret_range (δ b) z
  intro same
  have eq := same.mp hz
  rw [hi] at eq
  exact dark i eq

#print axioms avoid_gap

end Cerny177.Waves
