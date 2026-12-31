/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GateScale177
public import Cyclic177

/-!
# Paying for a virtual projection of a real block in the original alphabet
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

variable {K M n : ℕ} {l : List A}

open Function

/-- Repetitions of an arbitrary true word. -/
def copies (w : List A) : ℕ → List A
  | 0 => []
  | k+1 => w ++ copies w k

theorem copies_length (w : List A) (k : ℕ) : (copies w k).length = k*w.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

omit [Fintype Q] [DecidableEq Q] in
theorem run_copies (δ : A → Q → Q) (w : List A) (k : ℕ) (x : Q) :
    run δ (copies w k) x = (run δ w)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [copies,run_cat,comp_apply,ih,iterate_succ_apply]

/-- Add one symbol whose full cost is paid when translating to the true alphabet. -/
def wide (δ : A → Q → Q) (w : List A) : Option A → Q → Q
  | none => run δ w
  | some a => δ a

def expand (w : List A) : List (Option A) → List A
  | [] => []
  | none :: t => w ++ expand w t
  | some a :: t => a :: expand w t

theorem expand_length (hm : 0 < M) (le : w.length ≤ M) (a : List (Option A)) :
    (expand w a).length ≤ M*a.length := by
  induction a with
  | nil => simp [expand]
  | cons b a ih =>
    cases b <;> simp only [expand,List.length_append,List.length_cons,Nat.mul_succ] <;> omega

omit [Fintype Q] [DecidableEq Q] in
theorem expand_run (δ : A → Q → Q) (w : List A) (a : List (Option A)) :
    run (wide δ w) a = run δ (expand w a) := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    funext z
    cases b <;> simp only [run_cons,expand,ih,wide,run_cat,comp_apply]

omit [Fintype Q] [DecidableEq Q] in
theorem wide_run (δ : A → Q → Q) (w t : List A) :
    run (wide δ w) (t.map some) = run δ t := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    funext z
    rw [List.map_cons,run_cons,run_cons,ih]
    rfl

theorem Silent.wide (s : Silent δ v y f x r e) (hr : 0 < r) (hu : r < 1)
    (hm : 0 < M) (le : w.length ≤ M) :
    Silent (Waves.wide δ w) (v.map some) y f x (r^M) e := by
  intro a
  have eq : act (Waves.wide δ w) (a ++ v.map some) f y =
      act δ (expand w a ++ v) f y := by
    rw [act_apply,act_apply,run_cat,run_cat,wide_run,expand_run]
  rw [eq,← pow_mul]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.le hu.le (expand_length hm le a)) (abs_nonneg _)).trans
      (s (expand w a))

omit [Fintype Q] [DecidableEq Q] in
theorem wide_period (δ : A → Q → Q) (l : List A) (K i : ℕ) (z : Q) :
    run (wide δ (copies l K)) (List.replicate i none) z = ((run δ l)^[K])^[i] z := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ,run_cons,ih,wide,run_copies,iterate_succ_apply]

omit [DecidableEq Q] in
theorem wide_projection {B : Finset Q} (small : B.card ≤ K)
    (cover : ∀ z ∉ B, z ∈ periodicPts (run δ l)) :
    Copies (wide δ (copies l K)) [] none (periods (run δ l)) (clock (run δ l) K) := by
  refine ⟨positive_periods _, fun z ↦ ?_, fun z ↦ ?_⟩
  · simp only [wide,run_copies,run_nil]
    exact clock_agrees cover small z
  · refine ⟨_,mem_periods (clock_periodic cover small z),?_⟩
    rw [wide_period]
    exact (isPeriodicPt_minimalPeriod (run δ l) (clock (run δ l) K z)).iterate K

theorem Silent.block {B : Finset Q} (s : Silent δ v y f x r e) (hr : 0 < r)
    (hu : r < 1) (hm : 0 < M) (le : K*l.length ≤ M) (small : B.card ≤ K)
    (cover : ∀ z ∉ B, z ∈ periodicPts (run δ l)) (u t : List A) :
    ((r^M)^(2*(∑ d ∈ periods (run δ l), d) + u.length + t.length) *
      (virtualAt δ (clock (run δ l) K) (act δ u f) (t++v) y -
        act δ (u++t++v) f y))^2 * (1-(r^M)^2) ≤ 4*e^2 := by
  have a := s.wide (w := copies l K) hr hu hm (by rwa [copies_length])
  have b := (wide_projection small cover).weighted a (pow_pos hr M)
    (pow_lt_one₀ hr.le hu hm.ne') (u.map some) (t.map some)
  simp only [List.length_map,List.length_nil,Nat.add_zero,List.append_nil,
    ← List.map_append,virtualAt,act_apply,wide_run] at b
  simpa only [virtualAt,act_apply] using b

#print axioms Silent.block

end Cerny177.Waves
