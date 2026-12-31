/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ProbeForward180

/-!
# A short operator disagreement even after fixing the marked physical history
-/

@[expose] public section

noncomputable section

namespace Cerny180.Thin

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open Cerny179.Mark
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x b r g₀ a κ s B D E M V γ ε τ ρ : ℝ} {j n l m H k d K L : ℕ}

open Cerny177.Waves

variable {y i : Q} {t : List A} {h : Q → Q}

theorem shorten (vis : ∃ z, run δ v z = y)
    (long : atCut δ v y ⬝ᵥ routeRow δ h g t ≠ 0) :
    ∃ s : List A, s.length ≤ Fintype.card Q ∧ atCut δ v y ⬝ᵥ routeRow δ h g s ≠ 0 := by
  let r := routeRow δ h g []
  let F : (Q → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun D ↦ r ⬝ᵥ D
      map_add' := fun _ _ ↦ dotProduct_add ..
      map_smul' := fun _ _ ↦ dotProduct_smul .. }
  have e (u : List A) : F (Cerny133.Witness.act (see δ) (atCut δ v y) u) =
      atCut δ v y ⬝ᵥ routeRow δ h g u := by
    rw [see_cut]
    change routeRow δ h g [] ⬝ᵥ atCut δ (u++v) y = _
    rw [dotProduct_comm,evaluate_row,evaluate_row,List.nil_append]
  have ne : atCut δ v y ≠ 0 := by
    obtain ⟨z,hz⟩ := vis
    intro bad
    have eq := congrFun bad z
    simp [atCut,hz] at eq
  have jump : F (Cerny133.Witness.act (see δ) (atCut δ v y) t) ≠ 0 := by
    rwa [e]
  obtain ⟨s,ls,diff⟩ := Cerny133.Witness.short_witness (see δ) (atCut δ v y) ne
    (Fintype.card Q) (by rw [Module.finrank_pi]; omega) F t jump
  exact ⟨s,ls,by rwa [e] at diff⟩

def frame (δ : A → Q → Q) (R : List A) (h : Q → Q) :=
  (out δ R).filter fun x ↦ h x ≠ x

def physical (δ : A → Q → Q) (P : Finset Q) (R u : List A) :=
  act δ (u++R) (ones P)

def slice (δ : A → Q → Q) (P : Finset Q) (R : List A) (h : Q → Q) (u : List A)
    (j : ↥(frame δ R h)) : ℝ := physical δ P R u j.val

def testCol (δ : A → Q → Q) (R : List A) (h : Q → Q) (s : List A) (z : Q)
    (j : ↥(frame δ R h)) : ℝ := atCut δ s z (h j.val) - atCut δ s z j.val

theorem cut_eq (δ : A → Q → Q) (P : Finset Q) (R : List A) (h : Q → Q)
    (u t v : List A) (y : Q) :
    slice δ P R h u ⬝ᵥ testCol δ R h (t++v) y =
      atCut δ v y ⬝ᵥ routeRow δ h (physical δ P R u) t := by
  let f := physical δ P R u
  let D := fun z ↦ atCut δ (t++v) y (h z) - atCut δ (t++v) y z
  have keep : ∑ x ∈ frame δ R h, f x * D x = ∑ x, f x * D x := by
    apply sum_subset (subset_univ _)
    intro x _ miss
    by_cases m : x ∈ out δ R
    · have eq : h x = x := by_contra fun ne ↦ miss (mem_filter.mpr ⟨m,ne⟩)
      simp [D,eq]
    have off : f x = 0 := by
      unfold f physical
      rw [act_cat,act_apply]
      exact sum_eq_zero fun a _ ↦ ite_eq_right fun e ↦ m (mem_go.mpr ⟨a,mem_univ _,e⟩)
    rw [off,zero_mul]
  rw [evaluate_row]
  change (∑ j : ↥(frame δ R h), f j.val * D j.val) = _
  rw [← sum_coe_sort] at keep
  rw [keep]
  simp only [D,atCut,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    virtualAt,act_apply,f]

#print axioms cut_eq

end Cerny180.Thin
