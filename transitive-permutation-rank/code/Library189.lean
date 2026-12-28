/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pick189

/-!
# One list of suffix tests and a sparse certificate for each menu
-/

@[expose] public section

noncomputable section

namespace Cerny189.Follow

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny188.Charts Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}


variable {T : Finset (List A × Q)}

/-- To predict a full menu of motions it suffices to add T to the library. -/
structure Delta (δ : A → Q → Q) (z : List A) (L U : Finset (List A)) (e : ℕ)
    (T : Finset (List A × Q)) : Prop where
  sub : T ⊆ shift U L ×ˢ univ
  size : T.card ≤ e
  span : ∀ u ∈ U, ∀ v ∈ L, ∀ y : Q,
    col δ z (u ++ v,y) ∈ generated (col δ z) ((L ×ˢ univ) ∪ T)

/-- B is a price per motion, h is their allowed number, k is a bound on depth. -/
structure Library (δ : A → Q → Q) (z : List A) (B h k e : ℕ)
    (L : Finset (List A)) : Prop where
  base : [] ∈ L
  size : L.card ≤ (h+1)^k
  cost : ∀ v ∈ L, v.length ≤ k*B
  step : ∀ U, menu B h U → ∃ T, Delta δ z L U e T

theorem library (δ : A → Q → Q) (z : List A) (B h : ℕ)
    (room : Fintype.card Q < (e+1)*k) :
    ∃ L, Library δ z B h k e L := by
  have enough : Fintype.card Q < width δ z {[]} + (e+1)*k :=
    room.trans_le (Nat.le_add_left ..)
  obtain ⟨L,sub,size,cost,step⟩ := search (width δ z) (width_le δ z) enough B h
    (l:=0) (by simp)
  refine ⟨L,sub (mem_singleton_self _),?_,?_,?_⟩
  · simpa using size
  · simpa using cost
  intro U ok
  have inc := step U ok
  unfold width at inc
  rw [union_product] at inc
  obtain ⟨T,s,c,p⟩ := pick _ inc
  refine ⟨T,s,c,?_⟩
  exact fun u hu v hv y ↦ p (u++v,y) (mem_product.mpr
    ⟨shift_mem.mpr ⟨u,hu,v,hv,rfl⟩,mem_univ _⟩)

/-- The exceptional physical states depend only on the certificate, never on the cut. -/
def hit (δ : A → Q → Q) (z : List A) (T : Finset (List A × Q)) (x : Q) : Prop :=
  ∃ j ∈ T, run δ (j.1 ++ z) x = j.2

omit [Fintype Q] [DecidableEq A] in
theorem clear {x : Q} {j : List A × Q} (avoid : ¬hit δ z T x) (hj : j ∈ T) :
    col δ z j x = 0 := ite_eq_right (fun h ↦ avoid ⟨j,hj,h⟩)

omit [Fintype Q] [DecidableEq A] in
theorem col_cat (δ : A → Q → Q) (z u v : List A) (y x : Q) :
    col δ z (u++v,y) x = col δ z (v,y) (run δ u x) := by
  simp only [col,List.append_assoc,run_cat,Function.comp_apply]

end Cerny189.Follow
