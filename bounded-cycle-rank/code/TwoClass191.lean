/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cycles191

/-!
# A bounded word inducing one or two nonempty cycles
-/

@[expose] public section

noncomputable section

namespace Cerny191.Two

open Function Finset Cerny104 Cerny105 Cerny110
open scoped Classical

open Cerny177.Short

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S : Finset Q} {u v w z a p : List A} {K L b l n : ℕ} {α β h e : ℝ}

def twoClass (b : ℕ) : ClassTest.{uQ,uA} :=
  fun Q A _ _ δ _ => ∃ (a : List A) (C D : Finset Q), a.length ≤ b ∧ Pair δ a C D

structure Single (δ : A → Q → Q) (a : List A) (C : Finset Q) : Prop where
  circle : Cycle δ a C
  enter : ∀ x, run δ (rep a (Fintype.card Q)) x ∈ C

def oneClass (b : ℕ) : ClassTest.{uQ,uA} :=
  fun Q A _ _ δ _ => ∃ (a : List A) (C : Finset Q), a.length ≤ b ∧ Single δ a C

def atMostTwo (b : ℕ) : ClassTest.{uQ,uA} :=
  fun Q A _ _ δ z => oneClass b Q A δ z ∨ twoClass b Q A δ z

end Cerny191.Two
