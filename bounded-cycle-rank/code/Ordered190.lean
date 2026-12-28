/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ShortWitness190

/-!
# Comparisons indexed by a directed list of changes
-/

@[expose] public section

noncomputable section

namespace Cerny190

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Waves Cerny177.Quiet Cerny177.Short
open scoped Classical

namespace SignalTest

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w z : List A} {F : Finset Q}
    {I : Type} [Fintype I] {t : I → List A} {a : I → ℝ}
    {q s f : Q → ℝ} {b e r β C B : ℝ} {L H K l n : ℕ}

/-- A fixed comparison may charge many origins, but all changes are earlier
ordered pairs or the currently selected pair. -/
def OrderedSwaps {k : ℕ} (δ : A → Q → Q) (M : ℕ) (s t : Fin k → Q) : Prop :=
  ∀ i, ∃ u v : List A, u.length ≤ M ∧ v.length ≤ M ∧
    (∃ x, run δ u x = s i ∧ run δ v x = t i) ∧
    (∀ x, run δ u x = run δ v x ∨ ∃ j ≤ i, run δ u x = s j ∧ run δ v x = t j)

def Strict (δ : A → Q → Q) (F : Finset Q) (L : ℕ) : Prop :=
  ∃ u v : List A, u.length ≤ L ∧ v.length ≤ L ∧
    (∀ p, run δ v p ∈ F → run δ u p ∈ F) ∧
    ∃ p, run δ u p ∈ F ∧ run δ v p ∉ F

variable {k M : ℕ} {s t : Fin k → Q}

omit [Fintype Q] in
theorem OrderedSwaps.strict (sw : OrderedSwaps δ M s t)
    (sep : ∃ i, ¬ (run δ w (s i) ∈ F ↔ run δ w (t i) ∈ F)) (len : M + w.length ≤ L) :
    Strict δ F L := by
  let B := univ.filter fun i ↦ ¬ (run δ w (s i) ∈ F ↔ run δ w (t i) ∈ F)
  have bn : B.Nonempty := by simpa [B,Finset.Nonempty] using sep
  let i := B.min' bn
  have hi : i ∈ B := B.min'_mem bn
  obtain ⟨u,v,hu,hv,⟨x,hx,hx'⟩,act⟩ := sw i
  have dif (p : Q) :
      (run δ (u ++ w) p ∈ F ↔ run δ (v ++ w) p ∈ F) ∨
      (run δ (u ++ w) p = run δ w (s i) ∧ run δ (v ++ w) p = run δ w (t i)) := by
    simp only [run_cat,Function.comp_apply]
    rcases act p with he | ⟨j,hj,a,b⟩
    · exact Or.inl (by rw [he])
    rw [a,b]
    by_cases h : run δ w (s j) ∈ F ↔ run δ w (t j) ∈ F
    · exact Or.inl h
    have : j = i := le_antisymm hj (B.min'_le j (mem_filter.mpr ⟨mem_univ _,h⟩))
    right
    simp only [this, and_self]
  have ne := (mem_filter.mp hi).2
  have a : (u ++ w).length ≤ L := by rw [List.length_append]; omega
  have b : (v ++ w).length ≤ L := by rw [List.length_append]; omega
  by_cases h : run δ w (s i) ∈ F
  · have g : run δ w (t i) ∉ F := fun j ↦ ne (iff_of_true h j)
    refine ⟨_,_,a,b,?_,x,by simp only [run_cat,Function.comp_apply,hx,hx']; exact ⟨h,g⟩⟩
    intro p hp
    rcases dif p with eq | ⟨eq,_⟩
    · exact eq.mpr hp
    · exact eq.symm ▸ h
  · have g : run δ w (t i) ∈ F := by by_contra j; exact ne (iff_of_false h j)
    refine ⟨_,_,b,a,?_,x,by simp only [run_cat,Function.comp_apply,hx,hx']; exact ⟨g,h⟩⟩
    intro p hp
    rcases dif p with eq | ⟨_,eq⟩
    · exact eq.mp hp
    · exact eq.symm ▸ g

#print axioms OrderedSwaps.strict

end SignalTest

end Cerny190
