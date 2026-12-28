/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import CorePrice195

/-!
# A common random actual word with a high-occupancy region after each insertion
-/

@[expose] public section

noncomputable section

namespace Cerny195

open Finset Cerny104 Cerny105 Cerny137
open scoped Classical

namespace Play

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {u v w a : List A} {P R S T : Finset Q} {x y : Q}
    {γ t b c h : ℝ} {p : I → ℝ} {Y : I → Finset Q} {W : I → List A}

open Cerny149 Cerny174.Events

def vacancy (δ : A → Q → Q) (p : I → ℝ) (Y : I → Finset Q) (a w : List A)
    (x : Q) : ℝ :=
  avg p (fun j ↦ fresh δ (go δ (Y j) a) x w)

theorem occupancy (δ : A → Q → Q) (law : Law p) (Y : I → Finset Q)
    (a w : List A) (x : Q) :
    vacancy δ p Y a w x = 1 - hit p (fun i ↦ go δ (Y i) (a++w)) (run δ w x) := by
  have e (S : Finset Q) :
      fresh δ (go δ S a) x w = 1 - ones (go δ S (a++w)) (run δ w x) := by
    rw [go_append]
    unfold fresh ones
    split <;> simp
  simp only [vacancy,e,avg_sub,law.constant,hit]

theorem vacancy_nn (δ : A → Q → Q) (law : Law p) (Y : I → Finset Q)
    (a w : List A) (x : Q) : 0 ≤ vacancy δ p Y a w x := by
  rw [occupancy δ law]
  exact sub_nonneg.mpr (hit_le_one law _ _)

def bright [Fintype Q] (δ : A → Q → Q) (p : I → ℝ) (Y : I → Finset Q)
    (h : ℝ) (a w : List A) : Finset Q :=
  univ.filter (fun x ↦ vacancy δ p Y a w x ≤ h)

namespace Balance

theorem weak (H : Balance δ t γ b p Y W) (tp : 0 ≤ t) (a : List A) :
    avg p (fun i ↦ debit δ t γ b p W (go δ (Y i) a)) ≤ γ*a.length := by
  have nn := H.law.mono (fun i ↦ shrink_nn δ (Y i) a)
  rw [H.law.constant] at nn
  exact (le_add_of_nonneg_right (mul_nonneg tp nn)).trans (H.paid a)

theorem cost_at (H : Balance δ t γ b p Y W) (tp : 0 ≤ t) (a : List A) (x : Q) :
    avg p (fun i ↦ vacancy δ p Y a (W i) x) ≤ t+γ*a.length := by
  have q := H.law.mono (fun j ↦ H.missed tp (go δ (Y j) a) x)
  rw [avg_add,H.law.constant] at q
  have e := switch_avg p p (fun j i ↦ fresh δ (go δ (Y j) a) x (W i))
  exact e.ge.trans (q.trans (add_le_add_right (H.weak tp a) _))

theorem uncommon [Fintype Q] (H : Balance δ t γ b p Y W) (tp : 0 ≤ t)
    (h : ℝ) (a : List A) (x : Q) :
    h * avg p (fun i ↦ if x ∈ bright δ p Y h a (W i) then (0:ℝ) else 1) ≤
      t+γ*a.length := by
  rw [← avg_mul]
  refine (H.law.mono ?_).trans (H.cost_at tp a x)
  intro i
  simp only [bright,mem_filter,mem_univ,true_and]
  split
  · simpa only [mul_zero] using
      (vacancy_nn δ H.law Y a (W i) x)
  next h' => simpa only [mul_one] using (not_le.mp h').le

end Balance

#print axioms Balance.uncommon

end Play

end Cerny195
