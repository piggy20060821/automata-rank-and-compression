/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ProbeSpan180

/-!
# Readings of two real words after an arbitrary common tail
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

def pairRow (δ : A → Q → Q) (g : Q → ℝ) (a b t : List A) : Q → ℝ :=
  routeRow δ (run δ a) g t - routeRow δ (run δ b) g t

theorem pairValue (δ : A → Q → Q) (g : Q → ℝ) (a b t v : List A) (y : Q) :
    atCut δ v y ⬝ᵥ pairRow δ g a b t =
      virtualAt δ (run δ a) g (t++v) y - virtualAt δ (run δ b) g (t++v) y := by
  rw [pairRow,dotProduct_sub,evaluate_row,evaluate_row,sub_sub_sub_cancel_right]

variable {a b t : List A} {y : Q}

theorem pairShort (vis : ∃ z, run δ v z = y)
    (long : atCut δ v y ⬝ᵥ pairRow δ g a b t ≠ 0) :
    ∃ s : List A, s.length ≤ Fintype.card Q ∧ atCut δ v y ⬝ᵥ pairRow δ g a b s ≠ 0 := by
  let R := pairRow δ g a b []
  let F : (Q → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun D ↦ R ⬝ᵥ D
      map_add' := fun _ _ ↦ dotProduct_add ..
      map_smul' := fun _ _ ↦ dotProduct_smul .. }
  have e (u : List A) : F (Cerny133.Witness.act (see δ) (atCut δ v y) u) =
      atCut δ v y ⬝ᵥ pairRow δ g a b u := by
    rw [see_cut]
    change pairRow δ g a b [] ⬝ᵥ atCut δ (u++v) y = _
    rw [dotProduct_comm,pairValue,pairValue,List.nil_append]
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

def splitSet (δ : A → Q → Q) (R a b : List A) :=
  (out δ R).filter fun x ↦ run δ a x ≠ run δ b x

def splitRead (δ : A → Q → Q) (P : Finset Q) (R a b u : List A)
    (j : ↥(splitSet δ R a b)) : ℝ := physical δ P R u j.val

def splitTest (δ : A → Q → Q) (R a b s : List A) (z : Q)
    (j : ↥(splitSet δ R a b)) : ℝ :=
  atCut δ s z (run δ a j.val) - atCut δ s z (run δ b j.val)

theorem pairCut (δ : A → Q → Q) (P : Finset Q) (R a b u t v : List A) (y : Q) :
    splitRead δ P R a b u ⬝ᵥ splitTest δ R a b (t++v) y =
      atCut δ v y ⬝ᵥ pairRow δ (physical δ P R u) a b t := by
  let f := physical δ P R u
  let D := fun z ↦ atCut δ (t++v) y (run δ a z) - atCut δ (t++v) y (run δ b z)
  have keep : ∑ x ∈ splitSet δ R a b, f x * D x = ∑ x, f x * D x := by
    apply sum_subset (subset_univ _)
    intro x _ miss
    by_cases m : x ∈ out δ R
    · have eq : run δ a x = run δ b x :=
        by_contra fun ne ↦ miss (mem_filter.mpr ⟨m,ne⟩)
      simp [D,eq]
    have off : f x = 0 := by
      unfold f physical
      rw [act_cat,act_apply]
      exact sum_eq_zero fun a _ ↦ ite_eq_right fun e ↦ m (mem_go.mpr ⟨a,mem_univ _,e⟩)
    rw [off,zero_mul]
  rw [pairValue]
  change (∑ j : ↥(splitSet δ R a b), f j.val * D j.val) = _
  rw [← sum_coe_sort] at keep
  rw [keep]
  simp only [D,atCut,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,virtualAt,f]

#print axioms pairCut

end Cerny180.Thin
