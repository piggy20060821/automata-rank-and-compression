/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear witness shortening used in the pencil argument (adapted from round 053)
-/

@[expose] public section

/-! Arbitrary-field shortening of linear observations of real words. -/
namespace Cerny133.Witness
variable {K A V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A head letter is applied after the suffix in this (pullback) action. -/
def act (M : A → V →ₗ[K] V) (x : V) : List A → V
  | [] => x
  | a :: w => M a (act M x w)

def reach (M : A → V →ₗ[K] V) (x : V) (j : ℕ) : Submodule K V :=
  Submodule.span K {v | ∃ w : List A, w.length ≤ j ∧ act M x w = v}

theorem actual_mem (M : A → V →ₗ[K] V) (x : V) {w : List A} {j : ℕ}
    (h : w.length ≤ j) : act M x w ∈ reach M x j :=
  Submodule.subset_span ⟨w, h, rfl⟩

theorem reach_mono (M : A → V →ₗ[K] V) (x : V) (j : ℕ) :
    reach M x j ≤ reach M x (j+1) :=
  Submodule.span_mono (by rintro _ ⟨w, h, rfl⟩; exact ⟨w, by omega, rfl⟩)

theorem next_letter (M : A → V →ₗ[K] V) (x : V) (j : ℕ) (a : A) :
    reach M x j ≤ (reach M x (j+1)).comap (M a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, h, rfl⟩
  exact actual_mem M x (w := a :: w) (by simpa using h)

theorem plateau (M : A → V →ₗ[K] V) (x : V) (j : ℕ)
    (h : reach M x (j+1) = reach M x j) (w : List A) :
    act M x w ∈ reach M x j := by
  induction w with
  | nil => exact actual_mem M x (by simp)
  | cons a w ih =>
    rw [← h]
    exact next_letter M x j a ih

/-- The orbit span has stabilized by dimension minus one, for a nonzero start. -/
theorem short_span [FiniteDimensional K V] (M : A → V →ₗ[K] V) (x : V)
    (hx : x ≠ 0) (d : ℕ) (hd : Module.finrank K V ≤ d+1) (w : List A) :
    act M x w ∈ reach M x d := by
  by_contra h
  have noPlateau : ∀ j ≤ d, reach M x j < reach M x (j+1) := by
    intro j hj
    apply lt_of_le_of_ne (reach_mono M x j)
    intro heq
    have incl : reach M x j ≤ reach M x d := by
      apply Submodule.span_mono
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, by omega, rfl⟩
    exact h (incl (plateau M x j heq.symm w))
  have hn : ∀ j ≤ d+1, j+1 ≤ Module.finrank K (reach M x j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hx0 : x ∈ reach M x 0 := actual_mem M x (w := []) (by simp)
      let _inst : Nontrivial (reach M x 0) :=
        ⟨⟨⟨x, hx0⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    | succ j ih =>
      intro hj
      have hin := ih (by omega)
      have hs := Submodule.finrank_lt_finrank_of_lt (noPlateau j (by omega))
      omega
  have hu := Submodule.finrank_le (reach M x (d+1))
  have hl := hn (d+1) (by omega)
  omega

/-- Any nonzero linear observation is witnessed by an actual short word. -/
theorem short_witness [FiniteDimensional K V] (M : A → V →ₗ[K] V) (x : V)
    (hx : x ≠ 0) (d : ℕ) (hd : Module.finrank K V ≤ d+1)
    (f : V →ₗ[K] K) (w : List A) (hw : f (act M x w) ≠ 0) :
    ∃ u : List A, u.length ≤ d ∧ f (act M x u) ≠ 0 := by
  by_contra fail
  push Not at fail
  have h : reach M x d ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact fail u hu
  exact hw (h (short_span M x hx d hd w))
end Cerny133.Witness
