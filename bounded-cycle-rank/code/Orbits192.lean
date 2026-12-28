/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Spin192

/-!
# Labelling the cycle reached after the entry word
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny191.Two Cerny192.Game

namespace Many

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    {δ : A → Q → Q} {a : List A} {b q : ℕ} {R : I → Finset Q}

variable [Fintype Q] [DecidableEq Q]

/-- Disjoint recurrent cycles and the deterministic word putting all states there. -/
structure Orbits (δ : A → Q → Q) (a : List A) (R : I → Finset Q) : Prop where
  cycle : ∀ i, Cycle δ a (R i)
  apart : ∀ i k, i ≠ k → Disjoint (R i) (R k)
  cover : ∀ x, ∃ i, run δ (rep a (Fintype.card Q)) x ∈ R i

/-- A physical action yields its family of distinct cycles, indexed in the state universe. -/
theorem orbit_family [Nonempty Q] (few : (circuits (run δ a)).card ≤ q) :
    ∃ (I : Type uQ) (_ : Fintype I) (R : I → Finset Q),
      Nonempty I ∧ Fintype.card I ≤ q ∧ Orbits δ a R := by
  let I := ↥(circuits (run δ a))
  let R : I → Finset Q := Subtype.val
  have live : Nonempty I := by
    obtain ⟨x⟩ := ‹Nonempty Q›
    obtain ⟨C, mem, _⟩ := falls δ a x
    exact ⟨⟨C, mem⟩⟩
  have cyc (i : I) : Cycle δ a (R i) := mem_circuits.mp i.property
  refine ⟨I, inferInstance, R, live, ?_, cyc, ?_, ?_⟩
  · simpa only [I, Fintype.card_coe] using few
  · exact fun i k ne ↦ (cyc i).apart_of_ne (cyc k) fun eq ↦ ne (Subtype.ext eq)
  · intro x
    obtain ⟨C, mem, hx⟩ := falls δ a x
    exact ⟨⟨C, mem⟩, hx⟩

namespace Orbits

omit [DecidableEq Q] in
theorem live (P : Orbits δ a R) (i : I) : (R i).Nonempty := (P.cycle i).live

def land (P : Orbits δ a R) (x : Q) : I := (P.cover x).choose

omit [DecidableEq Q] in
theorem lands (P : Orbits δ a R) (x : Q) :
    run δ (rep a (Fintype.card Q)) x ∈ R (P.land x) := (P.cover x).choose_spec

omit [DecidableEq Q] in
theorem land_of_mem (P : Orbits δ a R) {x : Q} {i : I} (hx : x ∈ R i) :
    P.land x = i := by
  by_contra ne
  exact disjoint_left.mp (P.apart _ _ ne) (P.lands x) ((P.cycle i).stable _ x hx)

theorem route (P : Orbits δ a R) (sc : TransitiveAction δ) (i k : I) :
    ∃ u : List A, u.length < Fintype.card Q ∧ ∃ x ∈ R i, P.land (run δ u x) = k := by
  obtain ⟨x, hx⟩ := P.live i
  obtain ⟨y, hy⟩ := P.live k
  obtain ⟨u, len, hit⟩ := sc.short x y
  have pos : 0 < Fintype.card Q := (card_pos.mpr (P.live i)).trans_le (card_le_univ _)
  exact ⟨u, by omega, x, hx, P.land_of_mem (hit.symm ▸ hy)⟩

end Orbits

/-- The first part of a step. Every short transformation is represented and every
ordered pair is linked through at least one origin with substantial path weight. -/
structure Front (P : Orbits δ a R) (q : ℕ) (J : Type*) [Fintype J] where
  u : J → List A
  p : J → ℝ
  positive : ∀ j, 0 < p j
  total : ∑ j, p j = 1
  cost : ∀ j, (u j).length < Fintype.card Q
  full : ∀ v : List A, v.length < Fintype.card Q → ∃ j, run δ (u j) = run δ v
  paths : ∀ i k, ∃ j, 1 / (2 * (q : ℝ) ^ 2) ≤ p j ∧
    ∃ x ∈ R i, P.land (run δ (u j) x) = k

end Many

end Cerny192
