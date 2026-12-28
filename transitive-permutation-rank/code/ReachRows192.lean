/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Return189
public import Values191

/-!
# The exact time to span a family of transported rows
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

open Module

/-- All sources can be propagated by arbitrary words of a prescribed length budget. -/
def rows (δ : A → Q → Q) (X : Set (Q → ℝ)) (k : ℕ) : Submodule ℝ (Q → ℝ) :=
  Submodule.span ℝ {r | ∃ (f : Q → ℝ) (_ : f ∈ X) (w : List A),
    w.length ≤ k ∧ act δ w f = r}

variable {X : Set (Q → ℝ)}

theorem rows_mem (mem : f ∈ X) (short : u.length ≤ k) :
    act δ u f ∈ rows δ X k := Submodule.subset_span ⟨f,mem,u,short,rfl⟩

theorem rows_mono (i : k ≤ n) : rows δ X k ≤ rows δ X n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,hg,w,hw,rfl⟩
  exact rows_mem hg (hw.trans i)

omit [Fintype Q] [DecidableEq Q] in
theorem rows_short_aux {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (U : ℕ → Submodule ℝ E) (inc : Monotone U)
    (bound : finrank ℝ E ≤ finrank ℝ (U 0) + k) :
    U k = ⊤ ∨ ∃ j < k, U (j+1) ≤ U j := by
  by_cases mid : ∃ j < k, U (j+1) ≤ U j
  · exact Or.inr mid
  push Not at mid
  left
  have step (j : ℕ) (s : j ≤ k) : finrank ℝ (U 0)+j ≤ finrank ℝ (U j) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have lt := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (inc (Nat.le_succ _)) (mid j s))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt lt)
  by_contra thin
  exact not_le_of_gt (Submodule.finrank_lt thin) (bound.trans (step k le_rfl))

theorem rows_all (bound : Fintype.card Q ≤ finrank ℝ (rows δ X 0) + k)
    (mem : f ∈ X) (u : List A) : act δ u f ∈ rows δ X k := by
  have dim : finrank ℝ (Q → ℝ) ≤ finrank ℝ (rows δ X 0) + k := by
    rw [finrank_pi]
    exact bound
  rcases rows_short_aux (rows δ X) (fun _ _ h ↦ rows_mono h) dim with full|⟨j,hj,fix⟩
  · rw [full]
    exact Submodule.mem_top
  have step (a : A) : rows δ X j ≤ (rows δ X j).comap (act δ [a]) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,w,hw,rfl⟩
    change act δ [a] (act δ w g) ∈ rows δ X j
    rw [← act_cat]
    exact fix (rows_mem hg (by simpa using hw))
  apply rows_mono hj.le
  induction u using List.reverseRecOn with
  | nil => exact rows_mem mem (Nat.zero_le _)
  | append_singleton u a ih =>
    rw [act_cat]
    exact step a ih

#print axioms rows_all

end Game

end Cerny192
