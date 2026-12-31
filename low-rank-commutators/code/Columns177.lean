/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Block177
public import Ternary177

/-!
# A bounded ternary linear system on the transient positions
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

variable {K M n : ℕ} {l : List A} {B : Finset Q}

open Function

/-- A difference of indicator pullbacks restricted to a bounded set. -/
def deltaMap (B : Finset Q) (h : Q → Q) : (Q → ℝ) →ₗ[ℝ] (Fin B.card → ℝ) where
  toFun F i := F (B.equivFin.symm i) - F (h (B.equivFin.symm i))
  map_add' := by
    intro F G
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro z F
    ext i
    simp [mul_sub]

def atCut (δ : A → Q → Q) (v : List A) (y z : Q) : ℝ :=
  if run δ v z = y then 1 else 0

omit [Fintype Q] in
theorem in_tile (δ : A → Q → Q) (B : Finset Q) (h : Q → Q) (v : List A) (y : Q) :
    deltaMap B h (atCut δ v y) ∈ tile B.card := by
  apply Fintype.mem_piFinset.mpr
  intro i
  simp only [deltaMap, LinearMap.coe_mk, AddHom.coe_mk,atCut]
  split <;> split <;> simp

def see (δ : A → Q → Q) (a : A) : (Q → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun F z := F (δ a z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype Q] in
theorem see_cut (δ : A → Q → Q) (v : List A) (y : Q) (t : List A) :
    Cerny133.Witness.act (see δ) (atCut δ v y) t = atCut δ (t++v) y := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [Cerny133.Witness.act,ih]
    rfl

def pool (δ : A → Q → Q) (v : List A) (y : Q) (B : Finset Q) (h : Q → Q) :
    Set (Fin B.card → ℝ) :=
  {F | ∃ t : List A, t.length ≤ Fintype.card Q ∧
    deltaMap B h (atCut δ (t++v) y) = F}

theorem projected_span (visible : ∃ z, run δ v z = y) (B : Finset Q) (h : Q → Q)
    (t : List A) :
    deltaMap B h (atCut δ (t++v) y) ∈ Submodule.span ℝ (pool δ v y B h) := by
  obtain ⟨z,hz⟩ := visible
  have ne : atCut δ v y ≠ 0 := by
    intro eq
    have bad := congrFun eq z
    simp [atCut,hz] at bad
  have q := Cerny133.Witness.short_span (see δ) (atCut δ v y) ne (Fintype.card Q)
    (by rw [Module.finrank_pi]; omega) t
  have sub : Cerny133.Witness.reach (see δ) (atCut δ v y) (Fintype.card Q) ≤
      (Submodule.span ℝ (pool δ v y B h)).comap (deltaMap B h) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,m,rfl⟩
    change deltaMap B h (Cerny133.Witness.act (see δ) (atCut δ v y) u) ∈
      Submodule.span ℝ (pool δ v y B h)
    rw [see_cut]
    exact Submodule.subset_span ⟨u,m,rfl⟩
  rw [see_cut] at q
  exact sub q

/-- The same factor works for the full orbit, measured after projection, regardless
of the number of distinct short words. -/
theorem column_factor (visible : ∃ z, run δ v z = y) (small : B.card ≤ K) (h : Q → Q)
    (t : List A) : Factor (pool δ v y B h) (deltaMap B h (atCut δ (t++v) y)) (loss K) := by
  apply tile_factor small _ (in_tile ..) (projected_span visible B h t)
  rintro _ ⟨u,_,rfl⟩
  exact in_tile ..

/-- Evaluate a comparison on the current row. -/
def meter (B : Finset Q) (f : Q → ℝ) : (Fin B.card → ℝ) →ₗ[ℝ] ℝ where
  toFun G := ∑ i : Fin B.card, f (B.equivFin.symm i) * G i
  map_add' := by simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro z G
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    ring

theorem cost_formula (fixed : ∀ z ∉ B, h z = z) (δ : A → Q → Q) (v : List A)
    (y : Q) (f : Q → ℝ) :
    meter B f (deltaMap B h (atCut δ v y)) = act δ v f y - virtualAt δ h f v y := by
  let G (z : Q) := f z * (atCut δ v y z - atCut δ v y (h z))
  change ∑ i, G (B.equivFin.symm i) = _
  rw [Equiv.sum_comp B.equivFin.symm (fun z : B ↦ G z), ← sum_subtype B (fun _ ↦ Iff.rfl) G]
  have eq : ∑ z ∈ B, G z = ∑ z, G z := by
    apply sum_subset (subset_univ _)
    intro z _ nz
    simp [G,fixed z nz]
  rw [eq,act_apply,virtualAt,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  simp only [G,atCut]
  split <;> split <;> ring

#print axioms column_factor
#print axioms cost_formula

end Cerny177.Waves
