/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import FewCycle192
public import Physical104

/-!
# A strict power saving for minimum rank and for full synchronization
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

/-- This is the minimum over all input words, with no restriction on the rank. -/
theorem few_cycle_minimum (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℕ, ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q) (a : List A), (circuits (run δ a)).card ≤ q →
      ∃ w, (∀ u, (out δ w).card ≤ (out δ u).card) ∧
        w.length ^ degree q ≤ (C*(4*a.length+3)) ^ degree q *
          (Fintype.card Q) ^ (3*degree q-1) := by
  obtain ⟨C,step⟩ := few_cycle_rank.{uQ,uA} q hq
  refine ⟨C,?_⟩
  intro Q A _ _ δ a few
  let p := fun k ↦ ∃ z, (out δ z).card = k
  have ex : ∃ k, p k := ⟨_,[],rfl⟩
  obtain ⟨z,eq⟩ := Nat.find_spec ex
  obtain ⟨w,win,len⟩ := step δ a z few
  rw [eq] at win
  exact ⟨w,fun u ↦ win.trans (Nat.find_min' ex ⟨u,rfl⟩),len⟩

theorem few_cycle_reset (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℕ, ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q) (a : List A), (circuits (run δ a)).card ≤ q → Cerny104.Sync δ →
      ∃ w, (∀ x y, run δ w x = run δ w y) ∧
        w.length ^ degree q ≤ (C*(4*a.length+3)) ^ degree q *
          (Fintype.card Q) ^ (3*degree q-1) := by
  obtain ⟨C,step⟩ := few_cycle_rank.{uQ,uA} q hq
  refine ⟨C,?_⟩
  intro Q A _ _ δ a few live
  obtain ⟨z,all⟩ := live
  have one : (out δ z).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨x,_,rfl⟩ := mem_go.mp hi
    obtain ⟨y,_,rfl⟩ := mem_go.mp hj
    exact all x y
  obtain ⟨w,win,len⟩ := step δ a z few
  have m (x : Q) : run δ w x ∈ out δ w := mem_go.mpr ⟨x,mem_univ _,rfl⟩
  exact ⟨w,fun x y ↦ card_le_one.mp (win.trans one) _ (m x) _ (m y),len⟩

#print axioms few_cycle_minimum
#print axioms few_cycle_reset

end Many

end Cerny192
