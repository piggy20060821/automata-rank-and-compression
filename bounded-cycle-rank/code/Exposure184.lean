/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Reserve184
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Charging rare survivors by their expected arrivals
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

def live (δ : A → Q → Q) (v : List A) (y : Q) : ℝ :=
  if y ∈ out δ v then 1 else 0

def risk (δ : A → Q → Q) (w : Q → ℝ) (v : List A) : ℝ :=
  ∑ y, w y * live δ v y

omit [DecidableEq Q] in
theorem take_one (hp : Law p) (r : I → ℝ) : ∃ i, r i ≤ avg p r := by
  have ne : (univ : Finset I).Nonempty := by
    by_contra e
    have a := hp.2
    rw [not_nonempty_iff_eq_empty.mp e, sum_empty] at a
    exact zero_ne_one a
  obtain ⟨i, _, m⟩ := exists_min_image univ r ne
  exact ⟨i, (hp.constant (r i)).ge.trans (hp.mono fun j ↦ m j (mem_univ j))⟩

theorem live_le (δ : A → Q → Q) (u v : List A) (y : Q) :
    live δ (u++v) y ≤ act δ v (ones (out δ u)) y := by
  unfold live
  split_ifs with a
  · rw [out_append] at a
    obtain ⟨x,hx,b⟩ := mem_go.mp a
    apply le_trans _ (one_source (ones_nonneg (out δ u)) b)
    simp [ones,hx]
  · exact act_nonneg δ v (ones_nonneg _) y

theorem act_mono (δ : A → Q → Q) (v : List A) (hg : f ≤ g) :
    act δ v f ≤ act δ v g := by
  have a := act_nonneg δ v (sub_nonneg.mpr hg)
  rwa [map_sub, sub_nonneg] at a

theorem survive (hp : Law p) (paid : mean δ p W (ones (out δ u)) ≤ g)
    (v : List A) (y : Q) :
    avg p (fun i ↦ live δ ((u ++ W i) ++ v) y) ≤ live δ v y * act δ v g y := by
  by_cases a : y ∈ out δ v
  · rw [live, ite_eq_left a, one_mul]
    apply le_trans _ (act_mono δ v paid y)
    rw [shift_mean]
    apply hp.mono
    intro i
    rw [List.append_assoc]
    exact live_le δ u (W i ++ v) y
  · have e (i : I) : live δ ((u ++ W i) ++ v) y = 0 := by
      rw [live, out_append, ite_eq_right]
      exact fun m ↦ a (go_sub δ _ v m)
    simp only [e, hp.constant]
    rw [live, ite_eq_right a, zero_mul]

theorem inflate (t : ℝ) : Real.exp (1-t) * t ≤ 1 := by
  have a : t ≤ Real.exp (t-1) := by simpa using Real.add_one_le_exp (t-1)
  calc
    _ ≤ Real.exp (1-t) * Real.exp (t-1) :=
      mul_le_mul_of_nonneg_left a (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, show 1-t+(t-1)=0 by ring, Real.exp_zero]

theorem Reserves.step (res : Reserves δ L g) (hw : 0 ≤ w) (v : List A) :
    ∃ u : List A, u.length ≤ L ∧
      risk δ (fun y ↦ w y * Real.exp (1-act δ v g y)) (u++v) ≤ risk δ w v := by
  obtain ⟨u, J, _, q, V, hp, tt, paid⟩ := res
  obtain ⟨i, pick⟩ := take_one hp
    (fun i ↦ risk δ (fun y ↦ w y * Real.exp (1-act δ v g y)) ((u ++ V i)++v))
  refine ⟨u ++ V i, tt i, pick.trans ?_⟩
  unfold risk
  rw [avg_sum]
  apply sum_le_sum
  intro y _
  rw [avg_mul]
  have nn : 0 ≤ live δ v y := by unfold live; split <;> norm_num
  apply le_trans (mul_le_mul_of_nonneg_left (survive hp paid v y)
    (mul_nonneg (hw y) (Real.exp_pos _).le))
  calc
    _ = (w y * live δ v y) * (Real.exp (1-act δ v g y) * act δ v g y) := by ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hw y) nn) (inflate _)

end Shade

end Cerny184
