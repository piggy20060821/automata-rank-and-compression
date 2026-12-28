/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Separate137

/-!
# Finite saddle distributions via one skew-symmetric separation
-/

@[expose] public section

noncomputable section

namespace Cerny195

open Finset Cerny104 Cerny105 Cerny137
open scoped Classical

namespace Play

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {u v w a : List A} {P R S T : Finset Q} {x y : Q}
    {γ t b c h : ℝ} {p : I → ℝ} {Y : I → Finset Q} {W : I → List A}

theorem skew [Nonempty I] (D : I → I → ℝ) (op : ∀ i j, D i j = -D j i) :
    ∃ p, Law p ∧ ∀ i, avg p (D i) ≤ 0 := by
  have move (d : I → ℝ) (h : 0 ≤ d) : ∃ i, ∑ j, d j * D j i ≤ 0 := by
    by_contra! bad
    by_cases e : ∀ i, d i = 0
    · exact (lt_irrefl (0:ℝ)) (by simpa [e] using bad (Classical.arbitrary I))
    push Not at e
    obtain ⟨i,hi⟩ := e
    let s := ∑ x, d x * ∑ j, d j * D j x
    have ps : 0 < s := by
      exact sum_pos' (fun x _ ↦ mul_nonneg (h x) (bad x).le)
        ⟨i,mem_univ _,mul_pos (lt_of_le_of_ne (h i) (Ne.symm hi)) (bad i)⟩
    have eq : s = -s := by
      unfold s
      simp only [mul_sum,← sum_neg_distrib]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro x _
      rw [op j x]
      ring
    linarith
  obtain ⟨p,hp,neg⟩ := separate (fun _ ↦ 0) D (fun d h ↦ move d (fun i ↦ h i rfl))
  exact ⟨p,hp,fun i ↦ (neg i).1⟩

theorem switch_avg (p : I → ℝ) (q : J → ℝ) (f : I → J → ℝ) :
    avg p (fun i ↦ avg q (f i)) = avg q (fun j ↦ avg p (fun i ↦ f i j)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem saddle [Nonempty I] [Nonempty J] (F : I → J → ℝ) :
    ∃ (p : I × J → ℝ) (b : ℝ), Law p ∧
      (∀ x, avg p (fun z ↦ F x z.2) ≤ b) ∧ (∀ y, b ≤ avg p (fun z ↦ F z.1 y)) := by
  let D (z v : I × J) := F z.1 v.2 - F v.1 z.2
  obtain ⟨p,hp,h⟩ := skew D (fun i j ↦ by unfold D; ring)
  let g (x : I) := avg p (fun z ↦ F x z.2)
  let k (y : J) := avg p (fun z ↦ F z.1 y)
  have cross (i : I) (j : J) : g i ≤ k j := by
    have a := h (i,j)
    unfold D at a
    rw [avg_sub] at a
    exact sub_nonpos.mp a
  refine ⟨p,avg p (fun z ↦ g z.1),hp,?_,?_⟩
  · intro x
    have eq : avg p (fun z ↦ g z.1) = avg p (fun z ↦ k z.2) :=
      switch_avg p p (fun z v ↦ F z.1 v.2)
    rw [eq]
    exact (hp.constant (g x)).symm.le.trans (hp.mono (fun z ↦ cross x z.2))
  intro y
  exact (hp.mono (fun z ↦ cross z.1 y)).trans_eq (hp.constant (k y))

#print axioms saddle

end Play

end Cerny195
