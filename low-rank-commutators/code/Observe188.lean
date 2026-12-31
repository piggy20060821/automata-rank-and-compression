/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Closure188

/-!
# A failed terminal test witnesses one edge of a support derivation
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110
open scoped Classical

open Cerny187.Exchange

open Cerny187.Low Cerny180.Thin

namespace Join

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p r z : List A} {y : Q} {m n k H : ℕ} {t a b R : List A} {c d : A} {X Y S : Finset Q}
variable {F B : Finset Q} {E : List A → List A → Prop} {x : Q}

theorem edge_witness (cov : Cover δ E X Y)
    (hit : y ∈ go δ X v) (miss : y ∉ go δ Y v) :
    ∃ a b, E a b ∧ ∃ t : List A, y ∈ out δ (a++t++v) ∧ y ∉ out δ (b++t++v) := by
  let F := univ.filter fun i ↦ run δ v i ≠ y
  have e (S : Finset Q) : S ⊆ F ↔ y ∉ go δ S v := by
    constructor
    · intro sub mem
      obtain ⟨i,hi,r⟩ := mem_go.mp mem
      exact (mem_filter.mp (sub hi)).2 r
    exact fun no i hi ↦ mem_filter.mpr ⟨mem_univ _,fun r ↦ no (mem_go.mpr ⟨i,hi,r⟩)⟩
  have fails : ¬Safe δ E F := by
    intro cl
    exact (e X).mp (fixed.mp cov _ cl ((e Y).mpr miss)) hit
  unfold Safe at fails
  simp only [e,← out_append] at fails
  push Not at fails
  obtain ⟨a,b,edge,t,dark,light⟩ := fails
  exact ⟨a,b,edge,t,light,dark⟩

theorem attack (sc : TransitiveAction δ) (cov : Cover δ (Step δ k H) univ (out δ z)) :
    Attack δ z (2*Fintype.card Q+H) (k+1) 2 := by
  apply two_maps
  intro x v y live gone
  rw [out_append] at gone
  obtain ⟨a,b,⟨lim,fac⟩,t,hit,dark⟩ := edge_witness cov live gone
  obtain ⟨q,_,hq⟩ := mem_go.mp hit
  obtain ⟨d,short,route⟩ := short_path (sc x q)
  refine ⟨d,a,b,t,by omega,fac,?_,?_⟩
  · simp only [run_cat,Function.comp_apply,route] at hq ⊢
    exact hq
  intro i eq
  apply dark
  exact mem_go.mpr ⟨run δ d i,mem_univ _,by
    simp only [run_cat,Function.comp_apply] at eq ⊢
    exact eq⟩

/-- One closed image may be expanded by implications in any order. -/
theorem full_of_letters (sc : TransitiveAction δ) (c : A)
    (h : ∀ a : A, Cover δ E (out δ [c,a]) (out δ [c])) :
    Cover δ E univ (out δ [c]) := by
  have acc (w : List A) : Cover δ E (go δ (out δ [c]) w) (out δ [c]) := by
    induction w with
    | nil => rw [go_nil]; exact .sub (Subset.refl _)
    | cons a w ih =>
      have cv := h a
      change Cover δ E (out δ ([c]++[a])) _ at cv
      rw [out_append] at cv
      change Cover δ E (go δ _ ([a]++w)) _
      rw [go_append]
      exact (cv.post w).trans ih
  apply Cover.collect
  intro i _
  obtain ⟨w,reach⟩ := sc (run δ [c] i) i
  apply Cover.trans _ (acc w)
  exact .sub (singleton_subset_iff.mpr
    (mem_go.mpr ⟨_,mem_go.mpr ⟨i,mem_univ _,rfl⟩,reach⟩))

theorem full_of_input (h : ∀ c ∈ z, Cover δ E univ (out δ [c])) :
    Cover δ E univ (out δ z) := by
  induction z with
  | nil => exact .sub (by simp [out])
  | cons c z ih =>
    have f := ih fun d m ↦ h d (List.mem_cons_of_mem _ m)
    have t := (h c List.mem_cons_self).post z
    change Cover δ E univ (out δ ([c]++z))
    rw [out_append]
    exact f.trans t

#print axioms attack
#print axioms full_of_letters
#print axioms full_of_input

end Join

end Cerny188
