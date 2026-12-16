/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Orbit133
public import PencilExtension133

/-!
# The action modulo constant columns in explicit coordinates
-/

@[expose] public section

noncomputable section

namespace Cerny133

open Finset Function Cerny104 Cerny105 Cerny106 Cerny132 Matrix Polynomial

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {σ : Q → Q} {a : A} {x y z : Q} {t u v w : List A} {S T : Finset Q}
    {r i j k K q e B n m : ℕ}

abbrev Idx (z : Q) := {x : Q // x ≠ z}

theorem dimension (z : Q) : Fintype.card (Idx z) + 1 = Fintype.card Q := by
  let : Nonempty Q := ⟨z⟩
  have h := Fintype.card_subtype_compl (fun x ↦ x = z)
  rw [Fintype.card_subtype_eq] at h
  exact (congrArg (· + 1) h).trans (Nat.sub_add_cancel Fintype.card_pos)

def unitAt (z x : Q) (j : Idx z) : ℚ := if x = j.val then 1 else 0

def diffCol (z : Q) (v : Q → ℚ) (j : Idx z) := v j.val - v z

def transition (z : Q) (σ : Q → Q) : Matrix (Idx z) (Idx z) ℚ :=
  Matrix.of fun i j ↦ unitAt z (σ i.val) j - unitAt z (σ z) j

theorem unit_eval (z x : Q) (v : Q → ℚ) :
    unitAt z x ⬝ᵥ diffCol z v = v x - v z := by
  rw [dotProduct]
  by_cases e : x = z
  · subst x
    rw [sub_self]
    exact sum_eq_zero (fun i _ ↦ by simp [unitAt,Ne.symm i.property])
  rw [sum_eq_single (⟨x,e⟩ : Idx z)]
  · simp [unitAt,diffCol]
  · intro b _ ne
    have h : x ≠ b.val := fun a ↦ ne (Subtype.ext a.symm)
    simp [unitAt,h]
  simp

theorem row_eval (z x y : Q) (v : Q → ℚ) :
    (unitAt z x - unitAt z y) ⬝ᵥ diffCol z v = v x - v y := by
  rw [sub_dotProduct,unit_eval,unit_eval,sub_sub_sub_cancel_right]

theorem transition_eval (z : Q) (σ : Q → Q) (v : Q → ℚ) :
    transition z σ *ᵥ diffCol z v = diffCol z (v ∘ σ) := by
  funext i
  exact row_eval z (σ i.val) (σ z) v

theorem transition_prod (z : Q) (σ τ : Q → Q) :
    transition z σ * transition z τ = transition z (τ ∘ σ) := by
  apply Matrix.ext
  intro i j
  exact row_eval z (σ i.val) (σ z) (fun x ↦ unitAt z (τ x) j)

omit [Fintype Q] in
theorem transition_id (z : Q) : transition z id = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.one_apply]
  simp [transition,unitAt,Ne.symm j.property,Subtype.ext_iff]

theorem transition_pow (z : Q) (σ : Q → Q) (k : ℕ) :
    transition z σ ^ k = transition z (σ^[k]) := by
  induction k with
  | zero => rw [pow_zero,iterate_zero,transition_id]
  | succ k ih =>
    rw [pow_succ',ih,transition_prod,iterate_succ]

theorem word_eval (z : Q) (δ : A → Q → Q) (w : List A) (v : Q → ℚ) :
    (w.map (fun b ↦ transition z (δ b))).prod *ᵥ diffCol z v =
      diffCol z (v ∘ run δ w) := by
  induction w with
  | nil => simp; rfl
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,← mulVec_mulVec,ih,transition_eval]
    rfl

def variation (z : Q) (S : Finset Q) (σ : Q → Q) :=
  ∑ x ∈ S, (unitAt z (σ x) - unitAt z x)

theorem variation_eval (z : Q) (S : Finset Q) (σ : Q → Q) (v : Q → ℚ) :
    variation z S σ ⬝ᵥ diffCol z v = (∑ x ∈ S, v (σ x)) - (∑ x ∈ S, v x) := by
  rw [variation,sum_dotProduct,← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ ↦ row_eval ..)

end Cerny133
