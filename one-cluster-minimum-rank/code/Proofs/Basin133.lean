/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Difference133
public import Split133

/-!
# The nilpotent block contributed by points outside the cycles
-/

@[expose] public section

noncomputable section

namespace Cerny133

open Finset Function Cerny104 Cerny105 Cerny106 Cerny132 Matrix Polynomial

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {σ : Q → Q} {a : A} {x y z : Q} {t u v w : List A} {S T : Finset Q}
    {r i j k K q e B n m : ℕ}

abbrev OnLoop (σ : Q → Q) (z : Q) (i : Idx z) := i.val ∈ loopSet σ
abbrev Inside (σ : Q → Q) (z : Q) := {i : Idx z // OnLoop σ z i}
abbrev Outside (σ : Q → Q) (z : Q) := {i : Idx z // ¬OnLoop σ z i}

def inner (σ : Q → Q) (z : Q) : Matrix (Inside σ z) (Inside σ z) ℚ :=
  (transition z σ).toBlock (OnLoop σ z) (OnLoop σ z)

def outer (σ : Q → Q) (z : Q) : Matrix (Outside σ z) (Outside σ z) ℚ :=
  (transition z σ).toBlock (fun i ↦ ¬OnLoop σ z i) (fun i ↦ ¬OnLoop σ z i)

theorem outside_size (hz : z ∈ loopSet σ) :
    Fintype.card (Outside σ z) = Fintype.card Q - (loopSet σ).card := by
  let E : Outside σ z ≃ {x : Q // x ∉ loopSet σ} :=
    { toFun := fun i ↦ ⟨i.val.val,i.property⟩
      invFun := fun j ↦ ⟨⟨j.val,fun e ↦ j.property (e.symm ▸ hz)⟩,j.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr E,Fintype.card_subtype_compl (fun x ↦ x ∈ loopSet σ),
    Fintype.card_coe]

theorem inside_size (hz : z ∈ loopSet σ) :
    Fintype.card (Inside σ z) + 1 = (loopSet σ).card := by
  have h := Fintype.card_congr (Equiv.sumCompl (OnLoop σ z))
  rw [Fintype.card_sum] at h
  change Fintype.card (Inside σ z) + Fintype.card (Outside σ z) = Fintype.card (Idx z) at h
  rw [outside_size hz] at h
  have dim := dimension z
  have sz := card_le_univ (loopSet σ)
  omega

theorem off_zero (hz : z ∈ loopSet σ) (i j : Idx z) (hi : OnLoop σ z i)
    (hj : ¬OnLoop σ z j) : transition z σ i j = 0 := by
  have no {x : Q} (a : x ∈ loopSet σ) : x ≠ j.val := fun e ↦ hj (show j.val ∈ loopSet σ from e ▸ a)
  simp [transition,unitAt,no (loop_next hi),no (loop_next hz)]

theorem outer_nil (hz : z ∈ loopSet σ) : IsNilpotent (outer σ z) := by
  refine ⟨Fintype.card Q - (loopSet σ).card,?_⟩
  rw [outer,← split_last _ _ (off_zero hz),transition_pow]
  apply Matrix.ext
  intro i j
  have no (x : Q) :
      σ^[Fintype.card Q - (loopSet σ).card] x ≠ j.val.val :=
    fun eq ↦ j.property (show j.val.val ∈ loopSet σ from eq ▸ entered σ x)
  simp [transition,unitAt,no]

theorem split_transition (hz : z ∈ loopSet σ) :
    (transition z σ).charpoly =
      (inner σ z).charpoly * X ^ (Fintype.card Q - (loopSet σ).card) := by
  have h : (transition z σ).charpoly =
      (inner σ z).charpoly * (outer σ z).charpoly := split_char _ _ (off_zero hz)
  rw [h,nil_char _ (outer_nil hz),outside_size hz]

theorem inner_power (hz : z ∈ loopSet σ) (i j : Inside σ z) (k : ℕ) :
    (inner σ z ^ k) i j =
       (if σ^[k] i.val.val = j.val.val then (1:ℚ) else 0) -
       (if σ^[k] z = j.val.val then 1 else 0) := by
  rw [inner,← split_first _ _ (off_zero hz),transition_pow]
  rfl

end Cerny133
