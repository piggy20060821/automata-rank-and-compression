/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwoRanks189

/-!
# Extending observations after a rank-r ending
-/

@[expose] public section

noncomputable section

namespace Cerny189.Loops

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j : ℕ} {p : List A}
    {d r H l : ℕ} {F : Finset Q}



section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Type*} [AddCommGroup V] [Module ℝ V]

def changes (f : List A → E) (k : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ {x | ∃ t : List A, t.length ≤ k ∧ f t - f [] = x}

theorem changes_mem (f : List A → E) (le : u.length ≤ k) :
    f u - f [] ∈ changes f k := Submodule.subset_span ⟨_,le,rfl⟩

theorem changes_mono (f : List A → E) (le : k ≤ j) :
    changes f k ≤ changes f j := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t,h,rfl⟩
  exact changes_mem f (h.trans le)

variable [FiniteDimensional ℝ E]

theorem flat (S : ℕ → Submodule ℝ E) (incr : Monotone S)
    (bound : finrank ℝ (S (d+1)) ≤ d) :
    ∃ k ≤ d, S (k+1) ≤ S k := by
  by_contra! bad
  have growth (i) (hi : i ≤ d+1) : i ≤ finrank ℝ (S i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (incr (Nat.le_succ i)) (bad i (by omega)))
      exact (ih (by omega)).trans_lt h
  exact Nat.not_succ_le_self _ ((growth _ le_rfl).trans bound)

theorem extend (f : List A → E) (step : A → E →ₗ[ℝ] E)
    (move : ∀ a u, f (a::u) = step a (f u))
    (g : E →ₗ[ℝ] V) (defect : finrank ℝ (LinearMap.ker g) ≤ d)
    (same : ∀ u : List A, u.length ≤ d+1 → g (f u) = g (f []))
    (u : List A) : g (f u) = g (f []) := by
  have le : changes f (d+1) ≤ LinearMap.ker g := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t,h,rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub,same t h,sub_self])
  obtain ⟨k,hk,stop⟩ := flat (changes f) (fun _ _ h ↦ changes_mono _ h)
    ((Submodule.finrank_mono le).trans defect)
  have closed (a : A) : changes f k ≤ (changes f k).comap (step a) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t,h,rfl⟩
    change step a (f t - f []) ∈ changes f k
    rw [map_sub,← move,← move]
    apply stop
    rw [← sub_sub_sub_cancel_right (f (a::t)) (f [a]) (f [])]
    exact Submodule.sub_mem _ (changes_mem f (by simpa using h)) (changes_mem f (by simp))
  have ever : f u - f [] ∈ changes f k := by
    induction u with
    | nil => simp
    | cons a t ih =>
      have h := (Submodule.mem_comap.mp (closed a ih))
      rw [map_sub,← move,← move] at h
      have g := Submodule.add_mem _ h (stop (changes_mem f (u:=[a]) (by simp)))
      rwa [sub_add_sub_cancel] at g
  have h := LinearMap.mem_ker.mp (le (changes_mono _ (show k ≤ d+1 by omega) ever))
  exact sub_eq_zero.mp ((map_sub g ..).symm.trans h)

end

end Cerny189.Loops
