/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Frontier189

/-!
# Sparse expansion protects every small signed relation simultaneously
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


theorem narrow.layer (N : narrow J g G q) (sub : E ⊆ G) :
    ∃ F : Finset Q, E ⊆ F ∧ F ⊆ G ∧ F.card ≤ (q+1)*E.card ∧
      ∀ f : Q → ℝ, bearing f ⊆ G → orth J g f → Disjoint (bearing f) (F \ E) →
        orth J g (off E f) := by
  obtain ⟨T,s,c,span⟩ := restrictions J g E
  let S (i : I) := G.filter fun x ↦ g i x ≠ 0
  let F := E ∪ T.biUnion S
  refine ⟨F,subset_union_left,union_subset sub
    (biUnion_subset.mpr (fun _ _ ↦ filter_subset ..)),?_,?_⟩
  · have num : (T.biUnion S).card ≤ E.card*q :=
      (card_biUnion_le_card_mul T S q (fun _ hi ↦ N _ (s hi))).trans
        (Nat.mul_le_mul_right _ c)
    exact (card_union_le ..).trans ((Nat.add_le_add_left num _).trans (le_of_eq (by ring)))
  intro f small silent avoids
  refine silent.off_apply (span f ?_)
  intro i hi
  refine (Fintype.sum_subset ?_).trans (silent i (s hi))
  intro x hx
  obtain ⟨fx,gx⟩ := mul_ne_zero_iff.mp hx
  have m := mem_bearing.mpr fx
  have xF : x ∈ F := mem_union_right _ (mem_biUnion.mpr
    ⟨i,hi,mem_filter.mpr ⟨small m,gx⟩⟩)
  by_contra ne
  exact disjoint_left.mp avoids m (mem_sdiff.mpr ⟨xF,ne⟩)

omit [Fintype Q] [DecidableEq A] [DecidableEq I] in
theorem outside_lt {F : Finset Q} (s : E ⊆ F) (c : ¬Disjoint S (F \ E)) :
    (S \ F).card < (S \ E).card := by
  obtain ⟨x,a,b⟩ := not_disjoint_iff.mp c
  obtain ⟨y,n⟩ := mem_sdiff.mp b
  refine card_lt_card ((ssubset_iff_of_subset ?_).mpr
    ⟨x,mem_sdiff.mpr ⟨a,n⟩,fun u ↦ (mem_sdiff.mp u).2 y⟩)
  intro t ht
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp ht).1,fun h ↦ (mem_sdiff.mp ht).2 (s h)⟩

/-- The exceptional set depends on E and the size bound, not on any proposed row. -/
theorem narrow.expand (N : narrow J g G q) (sub : E ⊆ G) (m : ℕ) :
    ∃ X : Finset Q, E ⊆ X ∧ X ⊆ G ∧ X.card ≤ (q+1)^m * E.card ∧
      ∀ f : Q → ℝ, bearing f ⊆ G → orth J g f → (bearing f \ E).card ≤ m →
      ∀ x ∈ bearing f, x ∉ X →
        ∃ t, orth J g t ∧ x ∈ bearing t ∧ bearing t ⊆ bearing f \ E := by
  induction m generalizing E with
  | zero =>
    refine ⟨E,Subset.refl _,sub,by simp,?_⟩
    intro f _ _ none x xf ne
    exact False.elim (not_lt.mpr none (card_pos.mpr ⟨x,mem_sdiff.mpr ⟨xf,ne⟩⟩))
  | succ m ih =>
    obtain ⟨F,ef,fg,num,step⟩ := N.layer sub
    obtain ⟨X,fx,xg,size,next⟩ := ih fg
    refine ⟨X,Subset.trans ef fx,xg,?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_assoc]
      exact size.trans (Nat.mul_le_mul_left _ num)
    intro f small zero tags x xf ne
    by_cases a : Disjoint (bearing f) (F \ E)
    · refine ⟨off E f,step f small zero a,?_⟩
      rw [bearing_off]
      exact ⟨mem_sdiff.mpr ⟨xf,fun h ↦ ne (fx (ef h))⟩,Subset.refl _⟩
    have lower := outside_lt ef a
    obtain ⟨t,quiet,xt,sd⟩ := next f small zero (by omega) x xf ne
    refine ⟨t,quiet,xt,sd.trans ?_⟩
    intro y hy
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun u ↦ (mem_sdiff.mp hy).2 (ef u)⟩

theorem narrow.shell (N : narrow J g G q) (sub : E ⊆ G) (m : ℕ) :
    ∃ X : Finset Q, E ⊆ X ∧ X ⊆ G ∧ X.card ≤ (q+1)^(m-1) * E.card ∧
      ∀ f : Q → ℝ, bearing f ⊆ G → orth J g f → (bearing f).card ≤ m →
      ∀ x ∈ bearing f, x ∉ X →
        ∃ t, orth J g t ∧ x ∈ bearing t ∧ bearing t ⊆ bearing f \ E := by
  obtain ⟨X,s,u,b,d⟩ := N.expand sub (m-1)
  refine ⟨X,s,u,b,?_⟩
  intro f small zero card x xf ne
  by_cases clean : Disjoint (bearing f) E
  · exact ⟨f,zero,xf,fun _ h ↦ mem_sdiff.mpr ⟨h,disjoint_left.mp clean h⟩⟩
  have dec : (bearing f \ E).card < (bearing f).card := by
    simpa using outside_lt (empty_subset E)
      (show ¬Disjoint (bearing f) (E \ ∅) by simpa)
  exact d f small zero (by omega) x xf ne

end Cerny189.Small
