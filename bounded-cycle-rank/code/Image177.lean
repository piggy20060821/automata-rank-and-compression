/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Discount177
public import Periods125

/-!
# Comparing true words with periodic representatives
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

/-- The representative h z of the state reached from z after w is on a b-cycle.
Its next step agrees with the true state. No global retraction is assumed. -/
structure Copies (δ : A → Q → Q) (w : List A) (b : A) (P : Finset ℕ)
    (h : Q → Q) : Prop where
  positive : ∀ d ∈ P, 0 < d
  agree : ∀ z, δ b (h z) = δ b (run δ w z)
  cycle : ∀ z, ∃ d ∈ P, run δ (List.replicate d b) (h z) = h z

/-- A reading made after replacing the prefix by the representatives. -/
def virtualAt (δ : A → Q → Q) (h : Q → Q) (f : Q → ℝ) (s : List A) (y : Q) :=
  ∑ z, if run δ s (h z) = y then f z else 0

/-- A weighted stability requirement tested only on genuine words. -/
def Silent (δ : A → Q → Q) (v : List A) (y : Q) (f : Q → ℝ) (x r e : ℝ) :=
  ∀ u : List A, |act δ (u ++ v) f y - x| * r^u.length ≤ e

theorem Copies.signal (c : Copies δ w b P h) (f : Q → ℝ) (s : List A) (y : Q) :
    Signal P (fun j ↦ virtualAt δ h f (List.replicate j b ++ s) y) := by
  unfold virtualAt
  apply signals univ (fun z j ↦ if run δ (List.replicate j b ++ s) (h z) = y then f z else 0)
  intro z _
  obtain ⟨d,m,g⟩ := c.cycle z
  apply signal_of_repeat m
  intro i
  rw [List.replicate_add, List.append_assoc, run_cat, Function.comp_apply, g]

theorem Copies.later (c : Copies δ w b P h) (u s : List A) (y : Q)
    (f : Q → ℝ) (i : ℕ) :
    virtualAt δ h (act δ u f) (List.replicate (i+1) b ++ s) y =
      act δ (u ++ w ++ List.replicate (i+1) b ++ s) f y := by
  simp only [List.append_assoc]
  rw [act_cat, act_apply]
  simp only [virtualAt, List.replicate_succ, List.cons_append, run_cat,
    Function.comp_apply, run_cons, c.agree]

theorem Silent.pair (s : Silent δ v y f x r e) (hr : 0 < r) (hu : r ≤ 1)
    (a b : List A) (le : a.length ≤ b.length) :
    |act δ (b++v) f y - act δ (a++v) f y| * r^b.length ≤ 2*e := by
  have p := pow_le_pow_of_le_one hr.le hu le
  have h := (mul_le_mul_of_nonneg_left p (abs_nonneg _)).trans (s a)
  have z := abs_sub_le (act δ (b++v) f y) x (act δ (a++v) f y)
  rw [abs_sub_comm x] at z
  apply le_trans (mul_le_mul_of_nonneg_right z (pow_nonneg hr.le _))
  rw [add_mul, two_mul]
  exact add_le_add (s b) h

theorem Signal.mul_const {g : ℕ → ℝ} (s : Signal P g) (t : ℝ) :
    Signal P (fun j ↦ g j * t) := by
  intro r a ha hc
  unfold readAt
  simp only [← mul_assoc]
  rw [tsum_mul_right]
  have h := s r a ha hc
  unfold readAt at h
  simp only [← mul_assoc] at h
  rw [h, zero_mul]

/-- The lost accuracy of one virtual insertion depends on the sum of the periods,
not on any common period or their pairwise products. -/
theorem Copies.weighted (c : Copies δ w b P h) (s : Silent δ v y f x r e)
    (hr : 0 < r) (hu : r < 1) (u t : List A) :
    (r^(2 * (∑ d ∈ P, d) + u.length + w.length + t.length) *
      (virtualAt δ h (act δ u f) (t++v) y - act δ (u++w++t++v) f y))^2 *
        (1-r^2) ≤ 4*e^2 := by
  let j := u.length + w.length + t.length
  let z := act δ (u++w++t++v) f y
  let g (i : ℕ) :=
    (virtualAt δ h (act δ u f) (List.replicate i b ++ (t++v)) y - z)*r^j
  obtain ⟨d,m,_⟩ := c.cycle y
  have apply_c : Signal P g :=
    ((c.signal (act δ u f) (t++v) y).sub (signal_const ⟨d,m⟩ z)).mul_const _
  have silent (i : ℕ) : |g (i+1)| * r^(i+1) ≤ 2*e := by
    unfold g z
    rw [abs_mul, abs_of_nonneg (pow_nonneg hr.le _), mul_assoc, ← pow_add, c.later]
    have q := s.pair hr hu.le (u++w++t) (u++w++List.replicate (i+1) b++t)
      (by simp only [List.length_append, List.length_replicate]; omega)
    rw [show j+(i+1) = (u++w++List.replicate (i+1) b++t).length by
      simp only [j, List.length_append, List.length_replicate]; omega]
    simpa only [List.append_assoc] using q
  have ht := apply_c.weighted c.positive hr hu silent
  simp only [g,z,j,List.replicate_zero,List.nil_append,pow_add] at ht
  simp only [pow_add]
  convert ht using 1 <;> ring

#print axioms Copies.weighted

end Cerny177.Waves
