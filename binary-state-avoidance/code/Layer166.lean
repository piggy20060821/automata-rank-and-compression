/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Query166

/-!
# Finite sums on lists of a prescribed length
-/

@[expose] public section

noncomputable section

namespace Cerny166

open Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {a : List α} {n : ℕ}

def pushLetter (p : List α × α) := p.2 :: p.1

omit [Fintype α] [DecidableEq α] in
theorem push_inj : Function.Injective (pushLetter (α:=α)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩
  simp [pushLetter,and_comm]

def layer (α : Type*) [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => (layer α n ×ˢ univ).image pushLetter

def layers (α : Type*) [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => insert [] ((layers α n ×ˢ univ).image pushLetter)

theorem layer_mem : a ∈ layer α n ↔ a.length = n := by
  induction n generalizing a with
  | zero => simp [layer]
  | succ n ih =>
    cases a <;> simp [layer,pushLetter,ih]

theorem layers_mem : a ∈ layers α n ↔ a.length ≤ n := by
  induction n generalizing a with
  | zero => simp [layers]
  | succ n ih =>
    cases a <;> simp [layers,pushLetter,ih]

theorem layer_size (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    (layer α n).card = Fintype.card α ^ n := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    rw [layer,card_image_of_injective _ push_inj,card_product,card_univ,ih,pow_succ]

theorem layers_size (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    (layers α n).card ≤ (Fintype.card α+1)^n := by
  induction n with
  | zero => simp [layers]
  | succ n ih =>
    rw [layers]
    apply (card_insert_le _ _).trans
    rw [card_image_of_injective _ push_inj,card_product,card_univ,pow_succ,Nat.mul_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_pos (by omega))

theorem layer_step (n : ℕ) (f : List α → ℕ) :
    (∑ a ∈ layer α (n+1), f a) = ∑ a ∈ layer α n, ∑ x, f (x::a) := by
  rw [layer,sum_image push_inj.injOn,sum_product]
  rfl

theorem layer_flip (n : ℕ) (f : List α → ℕ) :
    (∑ a ∈ layer α n, f a.reverse) = ∑ a ∈ layer α n, f a := by
  apply sum_bij (fun a _ ↦ a.reverse)
  · exact fun _ h ↦ layer_mem.mpr (by rw [List.length_reverse,layer_mem.mp h])
  · intro a _ b _ e
    simpa using congrArg List.reverse e
  · exact fun a h ↦ ⟨a.reverse,layer_mem.mpr (by rw [List.length_reverse,layer_mem.mp h]),
      List.reverse_reverse _⟩
  · exact fun _ _ ↦ rfl

#print axioms layers_size
#print axioms layer_flip

end Cerny166
