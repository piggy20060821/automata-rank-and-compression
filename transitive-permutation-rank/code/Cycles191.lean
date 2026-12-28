/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Trade190

/-!
# Two rotations, counts and accuracy
-/

@[expose] public section

noncomputable section

namespace Cerny191

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Two

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}

def count (δ : A → Q → Q) (S : Finset Q) (u : List A) (F : Finset Q) : ℕ :=
  (S.filter (fun x ↦ run δ u x ∈ F)).card

def value (δ : A → Q → Q) (f : Q → ℝ) (u : List A) (F : Finset Q) : ℝ :=
  ∑ x, if run δ u x ∈ F then f x else 0

def Stable (δ : A → Q → Q) (S : Finset Q) (u : List A) : Prop :=
  ∀ x ∈ S, run δ u x ∈ S

def Accurate (δ : A → Q → Q) (f : Q → ℝ) (F : Finset Q) (h : ℝ) (L : ℕ) (e : ℝ) : Prop :=
  ∀ u : List A, u.length ≤ L → |value δ f u F - h| ≤ e

def row (C D : Finset Q) (α β : ℝ) (x : Q) : ℝ :=
  (if x ∈ C then α else 0) + (if x ∈ D then β else 0)

def rep (a : List A) (i : ℕ) : List A := (List.replicate i a).flatten

structure Cycle (δ : A → Q → Q) (a : List A) (S : Finset Q) : Prop where
  live : S.Nonempty
  stay : Stable δ S a
  reach : ∀ x ∈ S, ∀ y ∈ S, ∃ j < S.card, run δ (rep a j) x = y

structure Pair (δ : A → Q → Q) (a : List A) (C D : Finset Q) : Prop where
  left : Cycle δ a C
  right : Cycle δ a D
  apart : Disjoint C D
  enter : ∀ x, run δ (rep a (Fintype.card Q)) x ∈ C ∪ D

def det (δ : A → Q → Q) (C D F : Finset Q) (u v : List A) : ℝ :=
  ((count δ C u F:ℝ) - count δ C [] F) * ((count δ D v F:ℝ) - count δ D [] F)
    - ((count δ C v F:ℝ) - count δ C [] F) * ((count δ D u F:ℝ) - count δ D [] F)

end Two

end Cerny191
