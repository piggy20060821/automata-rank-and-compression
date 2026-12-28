/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Travel175

/-!
# An increasing span of traces with a paid first exit
-/

@[expose] public section

noncomputable section

namespace Cerny175

open Finset Module Cerny104 Cerny105 Cerny105.Rows Cerny110
open scoped Classical
universe u
variable {Q : Type u} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P S T U V I J C D : Finset Q} {p q w v z : List A} {x y : Q}
    {i j k b d m n r t : ℕ} {F : Set (Finset Q)} {f g : Q → ℚ}

def reach (δ : A → Q → Q) (F : Set (Finset Q)) (p : List A) (t : ℕ) :=
  Submodule.span ℚ {f | ∃ I ∈ F, ∃ J ∈ F, ∃ w : List A, w.length ≤ t ∧
    trace δ p I J w = f}

omit [Fintype Q] in
theorem in_reach (p : List A) (hi : I ∈ F) (hj : J ∈ F) (le : w.length ≤ t) :
    trace δ p I J w ∈ reach δ F p t := Submodule.subset_span ⟨I,hi,J,hj,w,le,rfl⟩

omit [Fintype Q] in
theorem reach_mono (δ : A → Q → Q) (F : Set (Finset Q)) (p : List A) (le : i ≤ j) :
    reach δ F p i ≤ reach δ F p j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨I,hi,J,hj,w,len,rfl⟩
  exact in_reach _ hi hj (len.trans le)

omit [Fintype Q] in
theorem first (δ : A → Q → Q) (F : Set (Finset Q)) (p : List A) :
    cuts δ F p ≤ reach δ F p 0 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨I,hi,J,hj,rfl⟩
  exact in_reach p hi hj (show ([] : List A).length ≤ 0 from le_rfl)

theorem Holds.reach_le (h : Holds δ p t) (hf : Invariant δ F) :
    reach δ F p t ≤ cuts δ F [] := by
  apply Submodule.span_le.mpr
  rintro _ ⟨I,hi,J,hj,w,len,rfl⟩
  change trace δ p I J w ∈ cuts δ F []
  rw [trace_cost (h len)]
  simpa only [cut,go_nil] using cut_mem δ [] (hf hi (p ++ w)) (hf hj (p ++ w))

theorem permanent (same : reach δ F p (i+1) ≤ reach δ F p i)
    (hi : I ∈ F) (hj : J ∈ F) (w : List A) : trace δ p I J w ∈ reach δ F p i := by
  have step (a : A) :
      reach δ F p i ≤ (reach δ F p (i+1)).comap (push (δ a)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨I',hi',J',hj',w',l,rfl⟩
    change push (δ a) (trace δ p I' J' w') ∈ reach δ F p (i+1)
    rw [trace_one]
    exact in_reach p hi' hj' (by simpa using l)
  induction w using List.reverseRecOn with
  | nil => exact in_reach p hi hj (Nat.zero_le _)
  | append_singleton v a ih =>
    rw [← trace_one]
    exact same (step a ih)

theorem growth (hi : I ∈ F) (hj : J ∈ F) (miss : trace δ p I J w ∉ reach δ F p t) :
    finrank ℚ (cuts δ F p) + t ≤ finrank ℚ (reach δ F p t) := by
  induction t with
  | zero => simpa using Submodule.finrank_mono (first δ F p)
  | succ t ih =>
    have m : trace δ p I J w ∉ reach δ F p t :=
      fun e => miss (reach_mono δ F p (Nat.le_succ t) e)
    have inc : reach δ F p t < reach δ F p (t+1) :=
      ⟨reach_mono δ F p (Nat.le_succ t),fun h => m (permanent h hi hj w)⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih m) (Submodule.finrank_lt_finrank_of_lt inc))

/-- By this time the span cannot miss any actual trace. -/
theorem exhaustion (hf : Invariant δ F) (h : Holds δ p (t+1))
    (cost : finrank ℚ (cuts δ F []) ≤ finrank ℚ (cuts δ F p) + t)
    (hi : I ∈ F) (hj : J ∈ F) (w : List A) :
    trace δ p I J w ∈ reach δ F p t := by
  by_contra miss
  have inc : reach δ F p t < reach δ F p (t+1) :=
    ⟨reach_mono δ F p (Nat.le_succ t),fun e => miss (permanent e hi hj w)⟩
  have l := growth hi hj miss
  have e := Submodule.finrank_lt_finrank_of_lt inc
  have u := Submodule.finrank_mono (h.reach_le hf)
  omega

end Cerny175
