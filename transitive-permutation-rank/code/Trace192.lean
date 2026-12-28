/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Prices192
public import StrictDrop192

/-!
# Strictly descending minima controlled by actual words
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

open Light
variable {P : Protocol δ q L I J} {π : I → ℝ} {N B M : ℕ}

/-- At each time one minimizing actual word. No compatibility of consecutive
minimizers is imposed. -/
structure Trace (δ : A → Q → Q) (F : Finset Q) (f : Q → ℝ) (budget : ℕ)
    (v : ℕ → List A) : Prop where
  short : ∀ j, (v j).length ≤ j*budget
  best : ∀ j (u : List A), u.length ≤ j*budget →
    test (pre δ (v j) F) f ≤ test (pre δ u F) f

variable {V : ℕ → List A} {d : ℕ}

theorem trace_exists (δ : A → Q → Q) (F : Finset Q) (f : Q → ℝ) (d : ℕ) :
    ∃ V, Trace δ F f d V := by
  choose V short best using fun j : ℕ ↦ minimum_pre δ f F (j*d)
  exact ⟨V,short,best⟩

theorem Trace.first (tr : Trace δ F f d V) (j : ℕ) :
    test (pre δ (V j) F) f ≤ test F f := by
  have h := tr.best j [] (by simp)
  have eq : pre δ [] F = F := by ext; simp
  rwa [eq] at h

theorem Trace.next (tr : Trace δ F f d V) (j : ℕ) (cost : u.length ≤ d) :
    test (pre δ (V (j+1)) F) f ≤ test (pre δ u (pre δ (V j) F)) f := by
  rw [← pre_cat]
  apply tr.best
  rw [List.length_append,Nat.add_mul,one_mul,add_comm]
  exact Nat.add_le_add (tr.short j) cost

def level (δ : A → Q → Q) (F : Finset Q) (f : Q → ℝ) (V : ℕ → List A) (j : ℕ) :=
  test (pre δ (V j) F) f

theorem Steady.trace_step [Nonempty Q] (st : Steady P π)
    (sc : TransitiveAction δ) (enough : L ≤ d) (tr : Trace δ F (origin P.R π) d V)
    (light : (out δ z).card * test F (origin P.R π) < 1)
    (j : ℕ) (pos : 0 < level δ F (origin P.R π) V j) :
    level δ F (origin P.R π) V (j+1) < level δ F (origin P.R π) V j := by
  have bound := (mul_le_mul_of_nonneg_left (tr.first j)
    (Nat.cast_nonneg (α:=ℝ) (out δ z).card)).trans_lt light
  obtain ⟨u,hu,smaller⟩ := st.drop sc pos bound
  exact (tr.next j (hu.trans enough)).trans_lt smaller

#print axioms Steady.trace_step

end Many

end Cerny192
