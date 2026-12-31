/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkAffine179

/-!
# A pointwise lower bound for a double-hit marker on a real history
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {μ : Law A} {x y : Q}

/-- Indicator of at least two original arrivals. -/
def twice (t : ℝ) : ℝ := if 1 ≤ t then 1 else 0

theorem bad_range (r : ℝ) : 0 ≤ bad r ∧ bad r ≤ 1 := by
  unfold bad; split <;> norm_num

theorem twice_range (r : ℝ) : 0 ≤ twice r ∧ twice r ≤ 1 := by
  unfold twice; split <;> norm_num

theorem twice_le (r : ℝ) : twice r ≤ excess r := by
  unfold twice
  split
  next h => exact h.trans (le_max_left ..)
  exact excess_nn r

theorem unit_err (δ : A → Q → Q) (P : Finset Q) (u : List A) (y : Q) :
    ∃ n : ℕ, error δ u (ones P) y = (n:ℝ)-1 := by
  have h := count_sources δ P {y} u
  rw [sum_singleton] at h
  exact ⟨_,by rw [error,h]⟩

theorem binary_count (δ : A → Q → Q) (P : Finset Q) (u v : List A) (y : Q) :
    bad (error δ (u++v) (ones P) y) + error δ v (ones (go δ P u)) y ≤
      twice (error δ (u++v) (ones P) y) * act δ v (ones (go δ P u)) y := by
  have sub : act δ v (ones (go δ P u)) y ≤ act δ (u++v) (ones P) y := by
    have h := act_nonneg δ v (sub_nonneg.mpr (Cerny178.Physical.ones_move δ P u))
    rw [map_sub,sub_nonneg] at h
    rw [act_cat]
    exact h y
  obtain ⟨n,e⟩ := unit_err δ P (u++v) y
  rw [e,error]
  rw [error] at e
  rcases n with _ | n
  · norm_num [twice,bad]
    push_cast at e
    linarith only [e,sub]
  rcases n with _ | n
  · norm_num [twice,bad]
    push_cast at e
    linarith only [e,sub]
  have q : 1 ≤ (Nat.succ (Nat.succ n):ℝ)-1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [twice,ite_eq_left q,one_mul]
  linarith only [(bad_range ((Nat.succ (Nat.succ n):ℝ)-1)).2]

def seen (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (y : Q) :=
  tagged δ P μ v y twice

theorem hit_raw (δ : A → Q → Q) (P : Finset Q) (h : Generated μ)
    (v : List A) (y : Q) : seen δ P μ v y ≤ raw δ P μ := by
  intro x
  apply h.mono
  intro u
  exact (mul_le_of_le_one_right (ones_nonneg (go δ P u) x) (twice_range _).2).trans
    (Cerny178.Physical.ones_move δ P u x)

theorem hit_plus (δ : A → Q → Q) (P : Finset Q) (h : Generated μ)
    (v : List A) (y : Q) : seen δ P μ v y ≤ tagged δ P μ v y excess := by
  intro x
  apply h.mono
  intro u
  exact mul_le_mul_of_nonneg_left (twice_le _) (ones_nonneg (go δ P u) x)

theorem total_hit (δ : A → Q → Q) (P : Finset Q) (h : Prob μ)
    (v : List A) (y : Q) :
    misses δ P μ v y + error δ v (held δ P μ) y ≤ act δ v (seen δ P μ v y) y := by
  let f := fun u ↦ twice (error δ (u++v) (ones P) y) • ones (go δ P u)
  have eq : seen δ P μ v y = fun z ↦ μ (fun u ↦ f u z) := by
    ext z
    simp only [seen,tagged,f,Pi.smul_apply,smul_eq_mul,mul_comm]
  unfold held
  rw [eq,← eval_act δ v μ f y,error,← eval_act δ v μ (fun u ↦ ones (go δ P u)) y,
    ← h.fixed 1,← eval_sub,misses,← eval_add]
  apply h.gen.mono
  intro u
  simp only [f,map_smul,Pi.smul_apply,smul_eq_mul]
  exact binary_count δ P u v y

#print axioms total_hit

end Cerny179.Mark
