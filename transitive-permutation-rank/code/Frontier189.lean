/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Package189

/-!
# A sparse family of linear equations on a finite point set
-/

@[expose] public section

noncomputable section

namespace Cerny189.Small

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny189.Follow Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j q a c : ℕ} {p : List A}
    {I : Type*} [DecidableEq I] {J : Finset I} {g : I → Q → ℝ} {f : Q → ℝ}


def orth (J : Finset I) (g : I → Q → ℝ) (f : Q → ℝ) :=
  ∀ i ∈ J, (∑ x, f x * g i x) = 0

def narrow (J : Finset I) (g : I → Q → ℝ) (G : Finset Q) (q : ℕ) :=
  ∀ i ∈ J, (G.filter fun x ↦ g i x ≠ 0).card ≤ q

def off (E : Finset Q) (f : Q → ℝ) (x : Q) := if x ∈ E then 0 else f x

omit [DecidableEq A] [DecidableEq I] in
theorem bearing_off (E : Finset Q) (f : Q → ℝ) :
    bearing (off E f) = bearing f \ E := by
  ext x
  simp [mem_bearing,off]
  grind

omit [DecidableEq A] [DecidableEq I] in
theorem orth.off_apply (zero : orth J g f)
    (inside : ∀ i ∈ J, (∑ x ∈ E, f x * g i x) = 0) :
    orth J g (off E f) := by
  intro i hi
  let a (x : Q) := if x ∈ E then f x * g i x else 0
  have eq (x : Q) : off E f x * g i x = f x * g i x - a x := by
    by_cases h : x ∈ E <;> simp [a,off,h]
  have s : ∑ x, a x = 0 := by
    rw [← Fintype.sum_subset (s:=E) (f:=a) (fun x h ↦ by
      by_contra e; exact h (ite_eq_right e))]
    exact (sum_congr rfl (fun _ hx ↦ ite_eq_left hx)).trans (inside i hi)
  simp only [eq,sum_sub_distrib,zero i hi,s,sub_self]

omit [Fintype Q] [DecidableEq A] [DecidableEq Q] in
theorem restrictions (J : Finset I) (g : I → Q → ℝ) (E : Finset Q) :
    ∃ T ⊆ J, T.card ≤ E.card ∧ ∀ f : Q → ℝ,
      (∀ i ∈ T, (∑ x ∈ E, f x * g i x) = 0) →
      ∀ i ∈ J, (∑ x ∈ E, f x * g i x) = 0 := by
  let v (i : I) (x : E) := g i x
  have h : finrank ℝ (generated v (∅ ∪ J)) ≤ finrank ℝ (generated v ∅) + E.card := by
    refine (Submodule.finrank_le _).trans ?_
    rw [finrank_pi,Fintype.card_coe]
    exact Nat.le_add_left ..
  obtain ⟨T,sub,num,span⟩ := pick _ h
  simp only [empty_union] at span
  refine ⟨T,sub,num,?_⟩
  intro f partials i hi
  let a : (E → ℝ) →ₗ[ℝ] ℝ := ∑ x : E, f x • LinearMap.proj x
  have eq (b : I) : a (v b) = ∑ x ∈ E, f x * g b x := by
    rw [sum_subtype E (p:=fun x ↦ x ∈ E) (F:=inferInstanceAs (Fintype E))
      (fun _ ↦ Iff.rfl)]
    simp [a,v,LinearMap.sum_apply]
  have le : generated v T ≤ LinearMap.ker a := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b,hb,rfl⟩
    exact LinearMap.mem_ker.mpr ((eq b).trans (partials b hb))
  rw [← eq]
  exact LinearMap.mem_ker.mp (le (span i hi))

end Cerny189.Small
