/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Local156

/-!
# Every output of a short word has a short merger inside that image
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Growth

open Finset Cerny104 Cerny155.Redirect Cerny156.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V C R P D E X Y Z : Finset Q} {L T h t l j i k b : ℕ} {u v w : List A} {x y : Q}

open Cerny105 Cerny149 Cerny151 Cerny152

theorem partner (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ u : List A, ∀ x y, run δ u x = run δ u y)
    {a c : ℕ} (pos : 0 < a) (cp : 0 < c)
    (size : 2 ≤ Fintype.card Q) (big : bound a c ≤ Fintype.card Q)
    (cheap : v.length+Fintype.card Q ≤ c*Fintype.card Q)
    (time : Fintype.card Q^2/a ≤ h+v.length)
    (two : 2 ≤ (out δ v).card) :
    ∃ y ∈ out δ v, y ≠ x ∧ ∃ u : List A, u.length ≤ h ∧ run δ u x = run δ u y := by
  by_contra! none
  have sub : out δ v ∩ close δ h {x} ⊆ {x} := by
    intro y e
    obtain ⟨t,d⟩ := mem_inter.mp e
    obtain ⟨z,f,u,k,q⟩ := mem_close.mp d
    rw [mem_singleton.mp f] at q
    exact mem_singleton.mpr (of_not_not fun ne ↦ none y t ne u k q)
  have no : ¬out δ v ⊆ close δ h {x} := by
    intro e
    have d := card_le_card ((subset_inter (Subset.refl _) e).trans sub)
    rw [card_singleton] at d
    omega
  have s : Free δ h {x} := by simp [Free]
  obtain ⟨X,d,_,z⟩ := expand (L:=0) sc reset pos cp size big cheap (by omega) s
    (singleton_nonempty _) no
  exact z.not_ge (card_le_card (d.trans sub))

theorem state (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ u : List A, ∀ x y, run δ u x = run δ u y)
    {a : ℕ} (pos : 0 < a) (size : 2 ≤ Fintype.card Q)
    (big : bound a 1 ≤ Fintype.card Q) (x : Q) :
    ∃ y, y ≠ x ∧ ∃ u : List A, u.length ≤ Fintype.card Q^2/a ∧
      run δ u x = run δ u y := by
  have out0 : out δ [] = univ := go_nil ..
  obtain ⟨y,_,e,f⟩ := partner (v:=[]) (x:=x) (h:=Fintype.card Q^2/a)
    sc reset pos (by decide : 0 < 1) size big (by simp) (by simp)
    (by rw [out0,card_univ];exact size)
  exact ⟨y,e,f⟩

/-- Extend the actual prefix v. In particular a cheap collapsed set
cannot be terminal among subsets merged by the given horizon. -/
theorem enlarge (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ u : List A, ∀ x y, run δ u x = run δ u y)
    {a c : ℕ} (pos : 0 < a) (cp : 0 < c)
    (size : 2 ≤ Fintype.card Q) (big : bound a c ≤ Fintype.card Q)
    (cheap : v.length+Fintype.card Q ≤ c*Fintype.card Q)
    (time : Fintype.card Q^2/a ≤ h+v.length)
    (r : R.Nonempty) (col : collapse δ v R x) (proper : R.card < Fintype.card Q) :
    ∃ y ∉ R, ∃ u : List A, u.length ≤ h ∧
      collapse δ (v++u) (insert y R) (run δ u x) := by
  have t : ∃ y ∉ R, ∃ u : List A, u.length ≤ h ∧ run δ u x = run δ u (run δ v y) := by
    by_cases two : 2 ≤ (out δ v).card
    · obtain ⟨q,b,n,u,l,e⟩ := partner (x:=x) sc reset pos cp size big cheap time two
      obtain ⟨y,rfl⟩ := in_range.mp b
      exact ⟨y,fun i ↦ n (col _ i),u,l,e⟩
    obtain ⟨y,_,d⟩ := not_subset.mp (show ¬univ ⊆ R from
      fun k ↦ proper.not_ge (by simpa using card_le_card k))
    obtain ⟨z,g⟩ := r
    have sub : {x,run δ v y} ⊆ out δ v :=
      insert_subset_iff.mpr ⟨in_range.mpr ⟨z,col _ g⟩,singleton_subset_iff.mpr
        (in_range.mpr ⟨y,rfl⟩)⟩
    refine ⟨y,d,[],Nat.zero_le _,?_⟩
    change x = run δ v y
    by_contra e
    exact two (by simpa [e] using card_le_card sub)
  obtain ⟨y,d,u,l,e⟩ := t
  refine ⟨y,d,u,l,?_⟩
  intro z m
  rw [run_cat,Function.comp_apply]
  rcases mem_insert.mp m with rfl|g
  · exact e.symm
  rw [col _ g]

#print axioms partner
#print axioms state
#print axioms enlarge

end Growth

end Cerny156
