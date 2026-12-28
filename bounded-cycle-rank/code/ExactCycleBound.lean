/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module
public import ComponentScale

/-!
# A bounded number of cycles: power bound with denominator (8q)^(q+1)

Each terminal component may choose a different word in the same input alphabet.
-/
@[expose] public section
noncomputable section

namespace Cerny192.Many
open Finset Cerny104 Cerny105 Cerny110 Cerny191.Two
open scoped Classical
universe u v

theorem local_minimum_power (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℕ, ∀ {Q : Type u} {A : Type v} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q) (b : ℕ), LocalFew δ q b →
        ∃ w, (∀ z, (out δ w).card ≤ (out δ z).card) ∧
          w.length ^ denominator q ≤ (C*(4*b+3)) ^ denominator q *
            (Fintype.card Q) ^ (3*denominator q-1) := by
  obtain ⟨C,step⟩ := regional_exact.{u,v} q hq
  refine ⟨C,?_⟩
  intro Q A _ _ δ b few
  let p := fun k ↦ ∃ z, (out δ z).card = k
  have ex : ∃ k, p k := ⟨_,[],rfl⟩
  obtain ⟨z,eq⟩ := Nat.find_spec ex
  obtain ⟨w,win,len⟩ := step δ b few.regionalWitness z
  rw [eq] at win
  exact ⟨w,fun u ↦ win.trans (Nat.find_min' ex ⟨u,rfl⟩),len⟩

theorem minimum_power (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℕ, ∀ {Q : Type u} {A : Type v} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q) (a : List A), (circuits (run δ a)).card ≤ q →
        ∃ w, (∀ z, (out δ w).card ≤ (out δ z).card) ∧
          w.length ^ denominator q ≤ (C*(4*a.length+3)) ^ denominator q *
            (Fintype.card Q) ^ (3*denominator q-1) := by
  obtain ⟨C,step⟩ := local_minimum_power.{u,v} q hq
  exact ⟨C,fun δ a few ↦ step δ a.length (local_few le_rfl few)⟩

theorem reset_power (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℕ, ∀ {Q : Type u} {A : Type v} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q) (a : List A), (circuits (run δ a)).card ≤ q → Cerny104.Sync δ →
        ∃ w, (∀ x y, run δ w x = run δ w y) ∧
          w.length ^ denominator q ≤ (C*(4*a.length+3)) ^ denominator q *
            (Fintype.card Q) ^ (3*denominator q-1) := by
  obtain ⟨C,step⟩ := minimum_power.{u,v} q hq
  refine ⟨C,?_⟩
  intro Q A _ _ δ a few live
  obtain ⟨z,all⟩ := live
  obtain ⟨w,win,len⟩ := step δ a few
  have one : (out δ z).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨x,_,rfl⟩ := mem_go.mp hi
    obtain ⟨y,_,rfl⟩ := mem_go.mp hj
    exact all x y
  have m (x : Q) : run δ w x ∈ out δ w := mem_go.mpr ⟨x,mem_univ _,rfl⟩
  exact ⟨w,fun x y ↦ card_le_one.mp ((win z).trans one) _ (m x) _ (m y),len⟩

end Cerny192.Many
