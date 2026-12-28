/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Saving192
public import Cycles192

/-!
# Any fixed number of cycles with arbitrary lengths
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Many

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A possibly different short witness on each terminal component. -/
def LocalFew (δ : A → Q → Q) (q b : ℕ) : Prop :=
  ∀ (S : Finset Q) (cl : Closed δ S), Inside δ S → S.Nonempty →
    ∃ a : List A, a.length ≤ b ∧ (circuits (run (localAction cl) a)).card ≤ q

theorem local_few (len : a.length ≤ b) (few : (circuits (run δ a)).card ≤ q) :
    LocalFew δ q b := by
  intro S cl _ _
  exact ⟨a,len,(local_circuits cl a).trans few⟩

omit [Fintype Q] in
theorem LocalFew.regionalWitness (has : LocalFew δ q b) : Regional δ q b := by
  intro S cl sc live
  have ne : Nonempty (↥S) := by
    obtain ⟨x,hx⟩ := live
    exact ⟨⟨x,hx⟩⟩
  obtain ⟨a,cost,few⟩ := has S cl sc live
  exact cycle_protocol (local_sc cl sc) cost few

/-- Uniform in b and in the lengths of all cycles. -/
theorem few_cycle_rank (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℕ, ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q) (a z : List A), (circuits (run δ a)).card ≤ q →
      ∃ w, (out δ w).card ≤ (out δ z).card ∧
        w.length ^ degree q ≤ (C*(4*a.length+3)) ^ degree q *
          (Fintype.card Q) ^ (3*degree q-1) := by
  obtain ⟨C,solve⟩ := regional_power.{uQ,uA} q hq
  exact ⟨C,fun δ a z few ↦ solve δ a.length (local_few le_rfl few).regionalWitness z⟩

#print axioms few_cycle_rank

end Many

end Cerny192
