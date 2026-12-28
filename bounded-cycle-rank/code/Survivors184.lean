/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Exposure184

/-!
# A logarithmic fractional cover of one true image
-/

@[expose] public section

noncomputable section

namespace Cerny184

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149
open scoped Classical

namespace Shade
universe uQ uA uI
variable {Q : Type uQ} {A : Type uA} {I : Type uI}
    [Fintype Q] [DecidableEq Q] [Fintype I] {δ : A → Q → Q}
    {f g h G w : Q → ℝ} {p : I → ℝ} {W : I → List A}
    {u v : List A} {L T k j : ℕ} {d b c B : ℝ}

theorem every_stage (res : Reserves δ L g) (hg : Bill δ f L b g)
    (hw : 0 ≤ w) (v : List A) (k : ℕ) :
    ∃ (u : List A) (h : Q → ℝ), u.length ≤ k*L ∧
      Bill δ f (k*L) (k*b) h ∧
      risk δ (fun y ↦ w y * Real.exp ((k:ℝ) - act δ v h y)) (u++v) ≤ risk δ w v := by
  induction k with
  | zero =>
    refine ⟨[], 0, by simp, ?_, ?_⟩
    · simpa using Bill.zero δ f 0
    · simp
  | succ k ih =>
    obtain ⟨u, h, t, bh, r⟩ := ih
    have nn : 0 ≤ (fun y ↦ w y * Real.exp ((k:ℝ)-act δ v h y)) :=
      fun y ↦ mul_nonneg (hw y) (Real.exp_pos _).le
    obtain ⟨a, t', nr⟩ := res.step nn (u++v)
    refine ⟨a++u, h + act δ u g, ?_, ?_, ?_⟩
    · rw [List.length_append, Nat.succ_mul]
      omega
    · rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      exact (bh.relax (Nat.le_add_right _ _) le_rfl).add
        ((hg.shift u).relax (by omega) le_rfl)
    · have eq : (fun y ↦ w y * Real.exp (((k+1:ℕ) : ℝ) - act δ v (h+act δ u g) y)) =
          fun y ↦ w y * Real.exp ((k:ℝ)-act δ v h y) * Real.exp (1-act δ (u++v) g y) := by
        ext y
        rw [Nat.cast_succ, map_add, Pi.add_apply, act_cat, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [eq, List.append_assoc]
      exact nr.trans r

theorem risk_entry (hw : 0 ≤ w) (v : List A)
    {y : Q} (a : y ∈ out δ v) : w y ≤ risk δ w v := by
  have l (i : Q) : 0 ≤ live δ v i := by unfold live; split <;> norm_num
  have q := single_le_sum (f := fun i ↦ w i * live δ v i)
    (fun i _ ↦ mul_nonneg (hw i) (l i)) (mem_univ y)
  unfold risk
  simpa only [live, ite_eq_left a, mul_one] using q

theorem uniform [Nonempty Q] (res : Reserves δ L g) (hg : Bill δ f L b g)
    (v : List A) (k : ℕ) :
    ∃ (u : List A) (h : Q → ℝ), u.length ≤ k*L ∧
      Bill δ f (k*L) (k*b) h ∧
      ∀ y ∈ out δ (u++v), (k:ℝ) - Real.log (Fintype.card Q) ≤ act δ v h y := by
  have nn : (0 : Q → ℝ) ≤ 1 := fun _ ↦ zero_le_one
  obtain ⟨u, h, t, bh, r⟩ := every_stage res hg nn v k
  refine ⟨u, h, t, bh, ?_⟩
  intro y hy
  have a := (risk_entry (w:=fun x ↦ (1:Q → ℝ) x * Real.exp ((k:ℝ)-act δ v h x))
    (fun x ↦ mul_nonneg (nn x) (Real.exp_pos _).le) _ hy).trans r
  simp only [Pi.one_apply, one_mul] at a
  have small : risk δ 1 v ≤ (Fintype.card Q:ℝ) := by
    unfold risk
    calc
      _ ≤ ∑ _x : Q, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        simp only [Pi.one_apply, one_mul, live]
        split <;> norm_num
      _ = _ := by simp
  have b := (Real.le_log_iff_exp_le (by positivity : 0 < (Fintype.card Q:ℝ))).mpr (a.trans small)
  linarith

end Shade

end Cerny184
