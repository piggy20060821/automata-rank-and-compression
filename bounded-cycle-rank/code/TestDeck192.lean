/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RankFromTest192
public import Covered192

/-!
# Preimages of arbitrary tests and the cost of a return
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Game

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b J K l m : ℕ} {q ρ σ ε : ℝ}

open Cerny191.Two

def pre (δ : A → Q → Q) (v : List A) (F : Finset Q) : Finset Q :=
  univ.filter fun x ↦ run δ v x ∈ F

@[simp] theorem mem_pre {x : Q} : x ∈ pre δ v F ↔ run δ v x ∈ F := by simp [pre]

theorem pre_cat (δ : A → Q → Q) (u v : List A) (F : Finset Q) :
    pre δ (u++v) F = pre δ u (pre δ v F) := by
  ext
  simp [run_cat]

theorem test_pre (δ : A → Q → Q) (v : List A) (F : Finset Q) (f : Q → ℝ) :
    test (pre δ v F) f = test F (act δ v f) := by
  rw [eval_act,value_sum,eval_test]
  rfl

/-- Distinct short preimages. The alphabet need not be finite. -/
def deck (δ : A → Q → Q) (U : Finset (Finset Q)) (L : ℕ) : Finset (Finset Q) :=
  univ.filter fun H ↦ ∃ F ∈ U, ∃ v : List A, v.length ≤ L ∧ pre δ v F = H

variable {U : Finset (Finset Q)}

@[simp] theorem mem_deck :
    S ∈ deck δ U L ↔ ∃ F ∈ U, ∃ v : List A, v.length ≤ L ∧ pre δ v F = S := by
  simp [deck]

theorem pre_mem_deck (within : u.length + n ≤ L) (start : S ∈ deck δ U n) :
    pre δ u S ∈ deck δ U L := by
  obtain ⟨F,hF,v,hv,rfl⟩ := mem_deck.mp start
  exact mem_deck.mpr ⟨F,hF,u++v,by rw [List.length_append]; omega,pre_cat ..⟩

def capped (U : Finset (Finset Q)) (h : ℝ) (f : Q → ℝ) : Prop :=
  ∀ S ∈ U, test S f ≤ h

theorem capped.act (cap : capped (deck δ U L) h f) (within : u.length + n ≤ L) :
    capped (deck δ U n) h (Cerny123.act δ u f) := by
  intro S mem
  rw [← test_pre]
  exact cap _ (pre_mem_deck within mem)

omit [Fintype Q] [DecidableEq Q] in
theorem capped.mid {g : Q → ℝ} (a : capped U h f) (b : capped U h g) :
    capped U h ((2:ℝ)⁻¹ • (f+g)) := by
  intro S mem
  rw [map_smul,map_add,smul_eq_mul]
  linarith only [a S mem,b S mem]

#print axioms capped.act

end Game

end Cerny192
