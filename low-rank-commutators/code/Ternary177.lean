/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Span133
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Uniform control on finite ternary systems
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical


variable {k K : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {M : ℕ} {W : Set V} {x : V} {d e : ℝ}

/-- A squared estimate on W extends to the indicated point with this factor. -/
def Factor (W : Set V) (x : V) (M : ℕ) :=
  ∀ (L : V →ₗ[ℝ] ℝ) (d e : ℝ), 0 ≤ d → 0 ≤ e →
    (∀ y ∈ W, (L y)^2 * d ≤ e) → (L x)^2 * d ≤ M * e

theorem Factor.mono (f : Factor W x M) (le : M ≤ K) : Factor W x K := by
  intro L d e pd pe small
  exact (f L d e pd pe small).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) pe)

theorem factor_exists (m : x ∈ Submodule.span ℝ W) : ∃ M, Factor W x M := by
  induction m using Submodule.span_induction with
  | mem y hy =>
    refine ⟨1,fun L d e _ _ a ↦ ?_⟩
    simpa using a y hy
  | zero =>
    refine ⟨0,fun L d e _ _ _ ↦ ?_⟩
    simp
  | add y z _ _ hy hz =>
    obtain ⟨a,ha⟩ := hy
    obtain ⟨b,hb⟩ := hz
    refine ⟨2*(a+b),fun L d e pd pe s ↦ ?_⟩
    have t := ha L d e pd pe s
    have q := hb L d e pd pe s
    rw [map_add]
    push_cast
    nlinarith only [t,q,mul_nonneg (sq_nonneg (L y - L z)) pd]
  | smul c y _ h =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := exists_nat_gt (c^2)
    refine ⟨b*a,fun L d e pd pe s ↦ ?_⟩
    rw [map_smul, smul_eq_mul, mul_pow, mul_assoc, Nat.cast_mul, mul_assoc]
    exact mul_le_mul hb.le (ha L d e pd pe s) (mul_nonneg (sq_nonneg _) pd)
      (Nat.cast_nonneg _)

/-- Each projected binary comparison has entries in this finite list. -/
def tile (k : ℕ) : Finset (Fin k → ℝ) :=
  Fintype.piFinset fun _ ↦ {(-1 : ℝ),0,1}

def leastFactor (W : Set V) (x : V) : ℕ :=
  if m : x ∈ Submodule.span ℝ W then Nat.find (factor_exists m) else 0

theorem least_spec (m : x ∈ Submodule.span ℝ W) : Factor W x (leastFactor W x) := by
  rw [leastFactor, dite_eq_left m]
  exact Nat.find_spec (factor_exists m)

def tileFactor (k : ℕ) : ℕ :=
  (tile k).powerset.sup fun W ↦ (tile k).sup fun x ↦ leastFactor (W : Set _) x

/-- One common finite factor for every ternary system with at most K coordinates. -/
def loss (K : ℕ) := (range (K+1)).sup tileFactor

theorem tile_factor {y : Fin k → ℝ} {S : Set (Fin k → ℝ)} (small : k ≤ K)
    (sub : S ⊆ ↑(tile k)) (good : y ∈ tile k) (mem : y ∈ Submodule.span ℝ S) :
    Factor S y (loss K) := by
  let F := (tile k).filter (fun x ↦ x ∈ S)
  have eq : (F : Set _) = S := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun h ↦ sub h)
  have inc : F ∈ (tile k).powerset := mem_powerset.mpr (filter_subset _ _)
  apply (least_spec mem).mono
  unfold loss
  apply le_trans _ (le_sup (f := tileFactor) (mem_range.mpr (Nat.lt_succ_of_le small)))
  unfold tileFactor
  apply le_trans _ (le_sup (f := fun W : Finset (Fin k → ℝ) ↦
    (tile k).sup fun x ↦ leastFactor (W : Set _) x) inc)
  rw [eq]
  exact le_sup (f := leastFactor S) good

#print axioms tile_factor

end Cerny177.Waves
