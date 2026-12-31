/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ProbeBasis180

/-!
# One real marked history with a lower bound on every linear test that sees it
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

variable {J : Type*} [Fintype J] {μ : Law A}

def occurrence (μ : Law A) (Z : List A → J → ℝ) (D : J → ℝ) : ℝ :=
  μ fun u ↦ bad (Z u ⬝ᵥ D)

omit [Fintype Q] in
/-- Keep the mark and all the high probability conditions simultaneously,
even though infinitely many linear tests are permitted. -/
theorem mark_pick (δ : A → Q → Q) (P : Finset Q) (h : Prob μ) (x : Q)
    (pos : 0 < held δ P μ x) (Z : List A → J → ℝ) (dim : Fintype.card J ≤ m) :
    ∃ u : List A, x ∈ go δ P u ∧ ∀ D : J → ℝ, Z u ⬝ᵥ D ≠ 0 →
      held δ P μ x ≤ ((m:ℝ)+1) * occurrence μ Z D := by
  let B := held δ P μ x
  let c := B/((m:ℝ)+1)
  have bp : 0 < B := pos
  have cp : 0 < c := by unfold c; positivity
  have eq : ((m:ℝ)+1)*c = B := mul_div_cancel₀ _ (by positivity)
  let low := {D : J → ℝ // occurrence μ Z D < c}
  obtain ⟨S,cnt,test⟩ := sublist (fun D : low ↦ D.val)
  by_contra! fail
  have bound (u : List A) : ones (go δ P u) x ≤ ∑ D ∈ S, bad (Z u ⬝ᵥ D.val) := by
    rw [ones]
    split
    next m' =>
      obtain ⟨D,ne,lt⟩ := fail u m'
      have lo : occurrence μ Z D < c :=
        (lt_div_iff₀' (by positivity : 0 < (m:ℝ)+1)).mpr lt
      obtain ⟨i,hi,hit⟩ := test (Z u) ⟨⟨D,lo⟩,ne⟩
      have one : bad (Z u ⬝ᵥ i.val) = 1 := ite_eq_right hit
      exact one.ge.trans (single_le_sum (f:=fun j : low ↦ bad (Z u ⬝ᵥ j.val))
        (fun _ _ ↦ (bad_range _).1) hi)
    exact sum_nonneg fun _ _ ↦ (bad_range _).1
  have high := h.gen.mono bound
  rw [eval_sum μ S (fun D u ↦ bad (Z u ⬝ᵥ D.val))] at high
  have low_sum := sum_le_sum (s:=S) (fun D _ ↦ D.property.le)
  rw [sum_const,nsmul_eq_mul] at low_sum
  have le : B ≤ S.card*c := high.trans low_sum
  have nm : (S.card:ℝ) ≤ m := Nat.cast_le.mpr (cnt.trans dim)
  linarith only [eq,le,cp,mul_le_mul_of_nonneg_right nm cp.le]

#print axioms mark_pick

end Cerny180.Thin
