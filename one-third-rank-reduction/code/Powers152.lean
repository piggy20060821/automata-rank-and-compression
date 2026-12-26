/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Quotient152

/-!
# Explicit bounded powers in a stable space
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

universe uQ
variable {Q : Type uQ} {p : Q → Q} {f g : Q → ℝ} {i j t n m s h k d : ℕ}
    {I : Finset (Finset Q)} {C : Finset Q} {G : Finset Q → Q → ℝ}

open Module

def phase (p : Q → Q) (t : ℕ) (f : Q → ℝ) := f ∘ p^[t]

@[simp] theorem phase_zero : phase p 0 f = f := rfl

theorem phase_add : phase p (i+j) f = phase p j (phase p i f) := by
  funext x
  simp only [phase,Function.comp_apply,Function.iterate_add_apply]

theorem phase_succ : phase p (i+1) f = phase p i f ∘ p := phase_add

theorem phase_comm : phase p i (phase p j f) = phase p j (phase p i f) := by
  rw [← phase_add,← phase_add,Nat.add_comm]

theorem phase_sub : phase p i (f-g) = phase p i f - phase p i g := rfl

def grid (p : Q → Q) (I : Finset (Finset Q)) (G : Finset Q → Q → ℝ) (n : ℕ) :=
  Submodule.span ℝ {f | ∃ C ∈ I, ∃ t ≤ n, f = phase p t (G C)}

theorem in_grid (p : Q → Q) (G : Finset Q → Q → ℝ) (c : C ∈ I) (b : t ≤ n) :
    phase p t (G C) ∈ grid p I G n := Submodule.subset_span ⟨C,c,t,b,rfl⟩

theorem grid_mono (p : Q → Q) (I : Finset (Finset Q)) (G : Finset Q → Q → ℝ)
    (b : m ≤ n) : grid p I G m ≤ grid p I G n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨C,c,t,j,rfl⟩
  exact in_grid p G c (j.trans b)

theorem grid_next (h : f ∈ grid p I G m) : f ∘ p ∈ grid p I G (m+1) := by
  suffices grid p I G m ≤ (grid p I G (m+1)).comap (LinearMap.funLeft ℝ ℝ p)
    from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨C,c,t,j,rfl⟩
  change phase p t (G C) ∘ p ∈ grid p I G (m+1)
  rw [← phase_succ]
  exact in_grid _ _ c (Nat.succ_le_succ j)

theorem grid_stop (stop : grid p I G (m+1) ≤ grid p I G m)
    (c : C ∈ I) (t : ℕ) : phase p t (G C) ∈ grid p I G m := by
  induction t with
  | zero => exact in_grid _ _ c (Nat.zero_le _)
  | succ t ih => rw [phase_succ]; exact stop (grid_next ih)

theorem grid_stable [Fintype Q] (b : Fintype.card Q ≤ n)
    (f : Q → ℝ) (h : f ∈ grid p I G n) : f ∘ p ∈ grid p I G n := by
  suffices grid p I G (n+1) ≤ grid p I G n from this (grid_next h)
  by_contra bad
  have size (i : ℕ) (l : i ≤ n+1) : i ≤ finrank ℝ (grid p I G i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have g : grid p I G i < grid p I G (i+1) := by
        refine ⟨grid_mono _ _ _ (Nat.le_succ _),fun k ↦ bad ?_⟩
        apply Submodule.span_le.mpr
        rintro _ ⟨C,c,t,_,rfl⟩
        exact grid_mono p I G (show i ≤ n by omega) (grid_stop k c t)
      exact lt_of_le_of_lt (ih (by omega)) (Submodule.finrank_lt_finrank_of_lt g)
  have c : n+1 ≤ finrank ℝ (Q → ℝ) :=
    (size (n+1) le_rfl).trans (Submodule.finrank_le _)
  rw [finrank_pi] at c
  omega

#print axioms grid_stable

end Cerny152
