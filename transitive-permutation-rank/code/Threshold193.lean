/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Power193
public import Physical104

/-!
# Minimum rank and reset for arbitrary extra letters with a transitive permutation subalphabet
-/

@[expose] public section

noncomputable section

namespace Cerny193

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Activity

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t s g d r H M N G B J₀ T₀ : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two Cerny149 Cerny150
variable {I J : Type*} [Fintype I] [Fintype J]

theorem transitive_minimum (h : ST δ) :
    ∃ w, (∀ u, (out δ w).card ≤ (out δ u).card) ∧
      Price (Fintype.card Q) (Nat.log 2 (Fintype.card Q)+1) w.length := by
  let p := fun k ↦ ∃ z, (out δ z).card = k
  have ex : ∃ k, p k := ⟨_,[],rfl⟩
  obtain ⟨z,eq⟩ := Nat.find_spec ex
  obtain ⟨w,win,len⟩ := transitive_power h z
  rw [eq] at win
  exact ⟨w,fun u ↦ win.trans (Nat.find_min' ex ⟨u,rfl⟩),len⟩

theorem transitive_reset (h : ST δ) (live : Cerny104.Sync δ) :
    ∃ w, (∀ x y, run δ w x = run δ w y) ∧
      Price (Fintype.card Q) (Nat.log 2 (Fintype.card Q)+1) w.length := by
  obtain ⟨z,all⟩ := live
  have one : (out δ z).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨x,_,rfl⟩ := mem_go.mp hi
    obtain ⟨y,_,rfl⟩ := mem_go.mp hj
    exact all x y
  obtain ⟨w,win,len⟩ := transitive_power h z
  have m (x : Q) : run δ w x ∈ out δ w := mem_go.mpr ⟨x,mem_univ _,rfl⟩
  exact ⟨w,fun x y ↦ card_le_one.mp (win.trans one) _ (m x) _ (m y),len⟩

#print axioms transitive_minimum
#print axioms transitive_reset

end Activity

end Cerny193
