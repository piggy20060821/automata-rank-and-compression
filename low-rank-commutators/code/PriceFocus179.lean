/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PriceReserve179
public import PeakMenu178

/-!
# Concentrating a near peak on any surviving point of an actual image
-/

@[expose] public section

noncomputable section

namespace Cerny179

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}
open Cerny177.Waves
variable {i j z₀ : Q} {b₀ : A} {Y D₀ : Finset Q} {η X R : ℝ} {l m h k₀ d r H J K : ℕ}

namespace Priced

open Cerny178.Peak

structure Focus (δ : A → Q → Q) (w : List A) (g : Q → ℝ) (i : Q) (H : ℕ) (X η : ℝ) :
    Prop where
  nn : 0 ≤ g
  supp : ∀ j, j ∉ out δ w → g j = 0
  high : X ≤ g i
  low : ∀ a : List A, a.length ≤ H → ∀ j, act δ a g j ≤ X+η

theorem Reserve.focus (s : Reserve δ v p f Y H T ε X η) (sc : TransitiveAction δ)
    (hw : w.length ≤ H) (hi : i ∈ out δ w) :
    ∃ u : List A, u.length ≤ p.length+2*H ∧ Focus δ w (act δ u f) i H X η := by
  obtain ⟨j,_,hj⟩ := mem_go.mp hi
  obtain ⟨q,hq⟩ := s.high.1
  obtain ⟨r,hr,route⟩ := sc.short q j
  have hn := s.size
  refine ⟨p++(r++w),by simp only [List.length_append]; omega,act_nonneg δ _ s.nn,?_,?_,?_⟩
  · intro z hz
    rw [← List.append_assoc,act_cat,act_apply]
    apply sum_eq_zero
    intro x _
    exact ite_eq_right (fun h ↦ hz (mem_go.mpr ⟨x,mem_univ _,h⟩))
  · rw [act_cat]
    exact hq.trans (push_atom (act_nonneg δ p s.nn) (by rw [run_cat,Function.comp_apply,route,hj]))
  intro a ha j
  rw [← act_cat,List.append_assoc]
  exact s.high.2 _ (by simp only [List.length_append]; omega) j

theorem Focus.menu (a : Focus δ w g i H X η)
    (hi : i ∈ P) (joins : Joins δ K H P i) : ∑ j ∈ P.erase i,g j ≤ K*η := by
  obtain ⟨r,cost,b⟩ := joins.share hi a.nn
  have h := (shared_add a.nn hi δ r).trans (a.low r cost _)
  exact b.trans (mul_le_mul_of_nonneg_left (by linarith only [h,a.high]) (Nat.cast_nonneg _))

theorem Reserve.test (s : Reserve δ v p f Y H T ε X η)
    (hy : y ∈ Y) (lu : u.length ≤ p.length+2*H) (lt : w.length ≤ H) :
    |act δ (w++v) (act δ u f) y - act δ v f y| ≤ η := by
  have np := (Fintype.card_pos_iff.mpr ⟨y⟩).trans_le s.size
  have L : lengthCost (u++w) ≤ T := by
    have nl : 1+(u++w).length ≤ p.length+10*H := by rw [List.length_append];omega
    unfold lengthCost
    apply le_trans _ s.room
    rw [add_comm]
    exact_mod_cast nl
  rw [← act_cat,← List.append_assoc]
  apply le_of_sq_le_sq _ s.pos.le
  rw [sq_abs]
  exact (s.read y hy _ L).trans ((mul_le_mul_of_nonneg_left L (sq_nonneg _)).trans s.tol)

#print axioms Reserve.focus
#print axioms Focus.menu
#print axioms Reserve.test

end Priced

end Cerny179
