/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Reach105
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.BigOperators.Module

/-!
# Strict growth of observable deviations and the bridge deadline
-/

@[expose] public section

noncomputable section

namespace Cerny105

open Finset Cerny104 Module
namespace Rows

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {S D : Finset Q} {i j : ℕ} {w v : List A}

def point (x : Q) (y : Q) : ℚ := if x = y then 1 else 0

def push (h : Q → Q) : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun f := fun z ↦ ∑ y, if h y = z then f y else 0
  map_add' v w := by
    funext z
    simp only [Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    split <;> simp
  map_smul' c v := by
    funext z
    simp [mul_sum]

theorem push_apply (h : Q → Q) (v : Q → ℚ) (z : Q) :
    push h v z = ∑ y, if h y = z then v y else 0 := rfl

theorem push_point (h : Q → Q) (x : Q) :
    push h (point x) = point (h x) := by
  funext z
  rw [push_apply,sum_eq_single x]
  · simp [point]
  · intro y _ n
    simp [point,Ne.symm n]
  simp

def mark (S : Finset Q) := ∑ x ∈ S, point x

def row (S : Finset Q) (h : Q → Q) := ∑ x ∈ S, point (h x)

omit [Fintype Q] in
theorem mark_apply (S : Finset Q) (x : Q) : mark S x = if x ∈ S then 1 else 0 := by
  simp [mark,Finset.sum_apply,point]

omit [Fintype Q] in
theorem row_zero (h : Q → Q) {x : Q} (bad : x ∉ S.image h) : row S h x = 0 := by
  rw [row,sum_apply]
  exact sum_eq_zero fun y hy ↦ ite_eq_right (fun e ↦ bad (mem_image.mpr ⟨y,hy,e⟩))

omit [Fintype Q] in
theorem row_full {h : Q → Q} (card : (S.image h).card = S.card) :
    row S h = mark (S.image h) := (sum_image (injOn_of_card_image_eq card)).symm

theorem push_row (S : Finset Q) (h g : Q → Q) :
    push g (row S h) = row S (g ∘ h) := by
  simp [row,map_sum,push_point]

def delta (δ : A → Q → Q) (S : Finset Q) (w : List A) :=
  row S (run δ w) - mark S

omit [Fintype Q] in
theorem nil_delta (δ : A → Q → Q) (S : Finset Q) : delta δ S [] = 0 := by
  simp [delta,row,mark]

def space (δ : A → Q → Q) (S : Finset Q) (i : ℕ) : Submodule ℚ (Q → ℚ) :=
  Submodule.span ℚ {x | ∃ w : List A, w.length ≤ i ∧ delta δ S w = x}

omit [Fintype Q] in
theorem belongs (δ : A → Q → Q) (S : Finset Q) (hw : w.length ≤ i) :
    delta δ S w ∈ space δ S i := Submodule.subset_span ⟨w,hw,rfl⟩

omit [Fintype Q] in
theorem space_le (δ : A → Q → Q) (S : Finset Q) (h : i ≤ j) :
    space δ S i ≤ space δ S j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,t,rfl⟩
  exact belongs δ S (t.trans h)

theorem one_difference (δ : A → Q → Q) (S : Finset Q) (v : List A) (a : A) :
    push (δ a) (delta δ S v) = delta δ S (v++[a]) - delta δ S [a] := by
  have e := push_row S id (δ a)
  simp only [Function.comp_id] at e
  change push (δ a) (mark S) = row S (δ a) at e
  rw [delta,map_sub,e,push_row,delta,delta,run_cat,sub_sub_sub_cancel_right]
  rfl

theorem stable (st : space δ S (i+1) ≤ space δ S i) (w : List A) :
    delta δ S w ∈ space δ S i := by
  have step (a : A) : space δ S i ≤ (space δ S (i+1)).comap (push (δ a)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,h,rfl⟩
    change push (δ a) (delta δ S v) ∈ space δ S (i+1)
    rw [one_difference]
    exact Submodule.sub_mem _ (belongs δ S (by simpa using h))
      (belongs δ S (by simp))
  induction w using List.reverseRecOn with
  | nil => rw [nil_delta]; exact Submodule.zero_mem _
  | append_singleton v a ih =>
    have e : push (δ a) (delta δ S v) ∈ space δ S (i+1) := step a ih
    rw [one_difference] at e
    have r := (space δ S (i+1)).add_mem e (belongs δ S
      (show [a].length ≤ i+1 by simp))
    rw [sub_add_cancel] at r
    exact st r

theorem grows (miss : ∃ w, delta δ S w ∉ space δ S i) :
    finrank ℚ (space δ S i) + 1 ≤ finrank ℚ (space δ S (i+1)) := by
  obtain ⟨u,m⟩ := miss
  exact Submodule.finrank_lt_finrank_of_lt (show space δ S i < space δ S (i+1) from
    ⟨space_le δ S (by omega),fun e ↦ m (stable e u)⟩)

theorem growth {w : List A} (miss : delta δ S w ∉ space δ S j)
    (ij : i ≤ j) : finrank ℚ (space δ S i) + (j-i) ≤ finrank ℚ (space δ S j) := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; subst i; simp
  | succ j ih =>
    by_cases h : i ≤ j
    · have m : delta δ S w ∉ space δ S j := fun e ↦ miss (space_le δ S (by omega) e)
      have b := ih m h
      have l := grows (i:=j) ⟨w,m⟩
      omega
    have sub : i=j+1 := by omega
    subst i
    simp

end Rows

end Cerny105
