/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Query166

/-!
# Comparing adaptive inverse queries by transposing two answers
-/

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Pressure
open scoped Classical

variable {m V t k n : ℕ} [NeZero m]
variable {σ τ : Plan m V} {l : List (Step m)} {x y z : Fin m}
    {s : Step m} {A B : Finset (Fin m)} {a b : List (Fin m)}

omit [NeZero m] in
theorem sameRow (e : y ∈ row V x) :
    ∀ z, (Equiv.swap x y z).val / V = z.val / V := by
  have a := (mem_filter.mp e).2
  intro z
  rw [Equiv.swap_apply_def]
  split
  · subst z
    exact a
  · split
    · subst z
      exact a.symm
    · rfl

def change (σ : Plan m V) (x y : Fin m) : Plan m V :=
  if e : y ∈ row V x then
    ⟨σ.val.trans (Equiv.swap x y),fun z ↦ (sameRow e _).trans (σ.property z)⟩
  else σ

omit [NeZero m] in
theorem change_twice (x y : Fin m) (σ : Plan m V) : change (change σ x y) x y = σ := by
  by_cases e : y ∈ row V x
  · apply Subtype.ext
    ext z
    simp only [change,e,dite_eq_left,Equiv.trans_apply,Equiv.swap_apply_self]
  · simp [change,e]

def exchange (x y : Fin m) : Equiv.Perm (Plan m V) :=
  ⟨fun σ ↦ change σ x y,fun σ ↦ change σ x y,
    change_twice x y,change_twice x y⟩

omit [NeZero m] in
theorem exchanged (e : y ∈ row V x) (σ : Plan m V) (z : Fin m) :
    (exchange x y σ).val z = Equiv.swap x y (σ.val z) := by
  simp [exchange,change,e]

/-- Previous answers determine whether any unexposed change is ever read. -/
theorem stable (h : ∀ a, σ.val a ∈ answers σ l z → τ.val a = σ.val a) :
    answers τ l z = answers σ l z ∧ (intact τ l z ↔ intact σ l z) := by
  induction l generalizing z with
  | nil => simp [answers,intact]
  | cons s l ih =>
    have sub : answers σ l (walk σ s z) ⊆ answers σ (s::l) z := by
      rw [answers]
      split
      · exact subset_insert ..
      · exact Subset.rfl
    have eq (a : asks V s z) : τ.val (z+s.1) = σ.val (z+s.1) := by
      apply h
      rw [answers,ite_eq_left a]
      exact mem_insert_self ..
    have step : walk τ s z = walk σ s z := by
      unfold walk reply
      split
      · rename_i a
        rw [eq a]
      · rfl
    obtain ⟨w,r⟩ := ih (z:=walk σ s z) (fun a p ↦ h a (sub p))
    refine ⟨?_,by rw [intact,intact,step,r]⟩
    rw [answers,answers,step,w]
    split
    · rename_i a
      rw [eq a]
    · rfl

theorem untouched (e : y ∈ row V x) (a : x ∉ answers σ l z) (b : y ∉ answers σ l z) :
    answers (exchange x y σ) l z = answers σ l z ∧
    (intact (exchange x y σ) l z ↔ intact σ l z) := by
  apply stable
  intro r h
  have p : σ.val r ≠ x := fun g ↦ a (g ▸ h)
  have q : σ.val r ≠ y := fun g ↦ b (g ▸ h)
  simp [exchanged e,Equiv.swap_apply_def,p,q]

theorem reflected (e : y ∈ row V x) (a : x ∈ answers σ l z) (b : y ∉ answers σ l z) :
    y ∈ answers (exchange x y σ) l z := by
  induction l generalizing z with
  | nil => simp [answers] at a
  | cons s l ih =>
    rw [answers] at a b ⊢
    by_cases read : asks V s z
    · rw [ite_eq_left read] at a b ⊢
      have no : σ.val (z+s.1) ≠ y := fun g ↦ b (mem_insert.mpr (Or.inl g.symm))
      by_cases eq : σ.val (z+s.1) = x
      · exact mem_insert.mpr (Or.inl (by rw [exchanged e,eq,Equiv.swap_apply_left]))
      have step : walk (exchange x y σ) s z = walk σ s z := by
        unfold walk reply
        simp only [ite_eq_left (show useRow V s.2 (z+s.1) from read),exchanged e,
          Equiv.swap_apply_def,eq,no,ite_false]
      rw [step]
      exact mem_insert_of_mem (ih ((mem_insert.mp a).resolve_left (Ne.symm eq))
        (fun m ↦ b (mem_insert_of_mem m)))
    · rw [ite_eq_right read] at a b ⊢
      have step : walk (exchange x y σ) s z = walk σ s z := by
        unfold walk reply
        simp only [ite_eq_right (show ¬useRow V s.2 (z+s.1) from read)]
      rw [step]
      exact ih a b

#print axioms reflected
#print axioms untouched

end Cerny166
