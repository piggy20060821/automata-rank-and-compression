/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Signed189

/-!
# Rank cannot grow under a real push of a signed row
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


omit [DecidableEq A] in
theorem act_sub (δ : A → Q → Q) (u : List A) (f : Q → ℝ) :
    bearing (act δ u f) ⊆ go δ (bearing f) u := by
  intro y hy
  by_contra ne
  apply mem_bearing.mp hy
  rw [act_apply]
  refine sum_eq_zero fun x _ ↦ ?_
  by_cases hx : f x = 0
  · simp [hx]
  exact ite_eq_right fun eq ↦ ne (mem_go.mpr ⟨x,mem_bearing.mpr hx,eq⟩)

omit [DecidableEq A] in
theorem single_push (alone : single δ S u x) (sub : bearing f ⊆ S)
    (nonzero : x ∈ bearing f) : run δ u x ∈ bearing (act δ u f) := by
  rw [mem_bearing,act_apply,sum_eq_single_of_mem x (mem_univ x)]
  · simpa using mem_bearing.mp nonzero
  intro y _ ne
  by_cases h : f y = 0
  · simp [h]
  exact ite_eq_right fun eq ↦ ne (alone y (sub (mem_bearing.mpr h)) eq)

omit [DecidableEq A] in
theorem Route.push (a : Route δ z L U R G E P) (support : bearing f ⊆ G \ E)
    (hu : u ∈ U) (back : go δ R u ⊆ R) : bearing (act δ u f) ⊆ P := by
  refine (act_sub ..).trans ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_go.mp hy
  obtain ⟨g,n⟩ := mem_sdiff.mp (support hx)
  exact a.move x g n _ hu back

omit [DecidableEq A] in
/-- A minimal-size nonzero constraint through one label cannot shed a term. -/
theorem full (quiet : silent δ z L [] f) (sub : bearing f ⊆ G)
    (num : (bearing f).card ≤ m) (fx : x ∈ bearing f)
    (low : x ∉ live δ z L G (m-1)) : (bearing f).card = m := by
  by_contra ne
  exact low (mem_filter.mpr ⟨sub fx,f,quiet,fx,sub,by omega⟩)

omit [DecidableEq A] in
theorem full_push (quiet : silent δ z L [] (act δ u f))
    (safe : bearing (act δ u f) ⊆ G \ live δ z L G (m-1)) (num : (bearing f).card ≤ m) :
    act δ u f = 0 ∨
      (Set.InjOn (run δ u) (bearing f) ∧
       bearing (act δ u f) = go δ (bearing f) u ∧
       (bearing (act δ u f)).card = m ∧
       bearing (act δ u f) ⊆ live δ z L G m \ live δ z L G (m-1)) := by
  by_cases empty : act δ u f = 0
  · exact Or.inl empty
  have exists_x : ∃ x, act δ u f x ≠ 0 := by
    by_contra! all
    exact empty (funext all)
  obtain ⟨x,hx⟩ := exists_x
  have fx := mem_bearing.mpr hx
  have gx := safe.trans sdiff_subset
  have l := act_sub δ u f
  have a := card_le_card l
  have b := go_le δ (bearing f) u
  have c := full quiet gx ((a.trans b).trans num) fx (mem_sdiff.mp (safe fx)).2
  refine Or.inr ⟨card_image_iff.mp (show (go δ (bearing f) u).card = _ by omega),
    eq_of_subset_of_card_le l (by omega),c,?_⟩
  intro y hy
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨gx hy,_,quiet,hy,gx,c.le⟩,(mem_sdiff.mp (safe hy)).2⟩

end Cerny189.Small
