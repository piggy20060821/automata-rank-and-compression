/-
Copyright (c) 2026–2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Tactic.Push

/-!
# Words and shortest pair mergers

A standalone extraction of the word action and the elementary shortest-path
lemmas used in the binary classification. Each list entry is one input letter.
-/

@[expose] public section

namespace Cerny104

variable {X A : Type*}

def run (δ : A → X → X) (w : List A) (x : X) := w.foldl (fun s a ↦ δ a s) x

@[simp] theorem run_nil (δ : A → X → X) (x : X) : run δ [] x = x := rfl

@[simp] theorem run_cons (δ : A → X → X) (a : A) (w : List A) (x : X) :
    run δ (a :: w) x = run δ w (δ a x) := rfl

theorem run_cat (δ : A → X → X) (v w : List A) :
    run δ (v ++ w) = run δ w ∘ run δ v := by
  funext x
  exact List.foldl_append

end Cerny104

namespace Cerny202.Pressure

open Cerny104 Finset

variable {Q A : Type*} {δ : A → Q → Q} {w : List A} {k t : ℕ}

/-- A pair with earliest possible merger at k. -/
def ExactPair (δ : A → Q → Q) (x y : Q) (k : ℕ) :=
  (∃ w : List A, w.length = k ∧ run δ w x = run δ w y) ∧
    ∀ u : List A, run δ u x = run δ u y → k ≤ u.length

theorem exactPair_exists {x y : Q} (h : run δ w x = run δ w y) :
    ∃ k, ExactPair δ x y k := by
  classical
  have h₀ : ∃ l, ∃ v : List A, v.length = l ∧ run δ v x = run δ v y :=
    ⟨w.length,w,rfl,h⟩
  exact ⟨Nat.find h₀,Nat.find_spec h₀,
    fun u hu ↦ Nat.find_min' h₀ ⟨u,rfl,hu⟩⟩

theorem ExactPair.descend {x y : Q} (h : ExactPair δ x y k) (ht : t ≤ k) :
    ∃ x y : Q, ExactPair δ x y t := by
  induction k generalizing x y with
  | zero => exact ⟨x,y,by rwa [show t = 0 by omega]⟩
  | succ k ih =>
    by_cases same : t = k+1
    · exact ⟨x,y,by rwa [same]⟩
    obtain ⟨⟨w,hw,he⟩,hl⟩ := h
    cases w with
    | nil => simp at hw
    | cons a w =>
      rw [List.length_cons] at hw
      apply ih (x := δ a x) (y := δ a y) _ (by omega)
      refine ⟨⟨w,by omega,he⟩,fun u hu ↦ ?_⟩
      have hlen := hl (a :: u) hu
      rw [List.length_cons] at hlen
      omega

theorem ExactPair.ne {x y : Q} (h : ExactPair δ x y k) (hk : 0 < k) : x ≠ y := by
  rintro rfl
  have := h.2 [] rfl
  simp at this
  omega

end Cerny202.Pressure
