/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Fit152

/-!
# Charging a group of equations once and separating variables
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

universe uQ
variable {Q : Type uQ} {G : ℕ → Finset Q → Prop} {H : Finset Q → Prop}
    {X Y Z R C : Finset Q} {x : Q} {I : Finset (Finset Q)}
    {E : ℕ → Finset Q → Q → ℝ} {T U V : Finset ℕ} {n m k s t W : ℕ}

def Occurs (I : Finset (Finset Q)) (E : ℕ → Finset Q → Q → ℝ) (t : ℕ) (x : Q) :=
  ∃ C ∈ I, E t C x ≠ 0

def Solves (I : Finset (Finset Q)) (E : ℕ → Finset Q → Q → ℝ)
    (T : Finset ℕ) (Z : Finset Q) := ∀ t ∈ T, ∀ C ∈ I, ∑ x ∈ Z, E t C x = 0

def CanCharge (H : Finset Q → Prop) (G : ℕ → Finset Q → Prop)
    (I : Finset (Finset Q)) (E : ℕ → Finset Q → Q → ℝ) (T : Finset ℕ) (W : ℕ) : Prop :=
  ∀ ⦃t⦄, t ∈ T → ∀ ⦃n R⦄, G (n+W) R →
    ∃ Y, G n Y ∧ Y ⊆ R ∧ ∀ ⦃Z⦄, Fits H Y Z → Solves I E {t} Z

theorem CanCharge.all (a : CanCharge H G I E T W) (g : Game H G) (b : U ⊆ T)
    (h : G (n+U.card*W) R) :
    ∃ Y, G n Y ∧ Y ⊆ R ∧ ∀ ⦃Z⦄, Fits H Y Z → Solves I E U Z := by
  induction U using Finset.induction_on generalizing R with
  | empty =>
    refine ⟨R,by simpa using h,Subset.rfl,?_⟩
    intro Z _ t m
    simp at m
  | @insert t U v ih =>
    rw [card_insert_of_notMem v,Nat.succ_mul,← Nat.add_assoc] at h
    obtain ⟨X,j,s,e⟩ := a (b (mem_insert_self ..)) h
    obtain ⟨Y,r,p,k⟩ := ih (fun _ m ↦ b (mem_insert_of_mem m)) j
    refine ⟨Y,r,p.trans s,?_⟩
    intro Z z i m
    rcases mem_insert.mp m with rfl | y
    · exact e (z.up p (g.hits r)) _ (mem_singleton_self _)
    exact k z i y

theorem paste (a : Fits H R Y) (b : Fits H R Z) (s : Solves I E U Y) (p : Solves I E V Z)
    (joint : ∀ i ∈ U, ∀ j ∈ V, ∀ x ∈ R, Occurs I E i x → Occurs I E j x → Fixed H R x) :
    ∃ X, Fits H R X ∧ Solves I E (U ∪ V) X := by
  classical
  let L (x : Q) := ∃ i ∈ U, Occurs I E i x
  let X := R.filter (fun x ↦ if L x then x ∈ Y else x ∈ Z)
  have fit : Fits H R X := by
    refine ⟨filter_subset ..,?_⟩
    intro x m f
    exact mem_filter.mpr ⟨m,by split;exact a.2 x m f;exact b.2 x m f⟩
  refine ⟨X,fit,?_⟩
  intro t c D d
  rcases mem_union.mp c with l | r
  · refine (same_sum fit a ?_).trans (s t l D d)
    intro x m f
    have j : L x := ⟨t,l,D,d,f⟩
    simp only [X,mem_filter,m,ite_eq_left j,true_and]
  refine (same_sum fit b ?_).trans (p t r D d)
  intro x m f
  by_cases e : L x
  · obtain ⟨i,w,n⟩ := e
    exact fit.eq b (joint i w t r x m n ⟨D,d,f⟩)
  simp only [X,mem_filter,m,ite_eq_right e,true_and]

theorem Solves.join (s : Solves I E U Z) (p : Solves I E V Z) :
    Solves I E (U ∪ V) Z := by
  intro t c
  exact (mem_union.mp c).elim (s t) (p t)

#print axioms paste

end Cerny152
