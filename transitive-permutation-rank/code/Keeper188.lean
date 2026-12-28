/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Horizon188

/-!
# Monotone representatives for an arbitrary fixed priority order
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}


variable {φ : Q → ℕ} {x y : Q}

/-- Earlier priorities win. The same order is used for all words. -/
def keepers (δ : A → Q → Q) (S : Finset Q) (φ : Q → ℕ) (w : List A) :=
  S.filter fun x ↦ ∀ y ∈ S, run δ w y = run δ w x → φ x ≤ φ y

def dropped (δ : A → Q → Q) (S : Finset Q) (φ : Q → ℕ) (w : List A) :=
  S \ keepers δ S φ w

theorem keepers_inj (δ : A → Q → Q) (S : Finset Q)
    (h : Function.Injective φ) (w : List A) :
    Set.InjOn (run δ w) (keepers δ S φ w) := by
  intro x hx y hy eq
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨c,d⟩ := mem_filter.mp hy
  exact h (le_antisymm (b y c eq.symm) (d x a eq))

theorem keepers_onto (δ : A → Q → Q) (S : Finset Q) (φ : Q → ℕ) (w : List A) :
    go δ (keepers δ S φ w) w = go δ S w := by
  refine Finset.Subset.antisymm (go_mono δ (filter_subset ..) w) ?_
  intro y hy
  obtain ⟨x,hx,e⟩ := mem_go.mp hy
  have m : (sources δ S w {y}).Nonempty :=
    ⟨x,mem_sources.mpr ⟨hx,mem_singleton.mpr e⟩⟩
  obtain ⟨t,ht,lo⟩ := exists_min_image _ φ m
  obtain ⟨a,b⟩ := mem_sources.mp ht
  have eq : run δ w t = y := mem_singleton.mp b
  refine mem_go.mpr ⟨t,mem_filter.mpr ⟨a,fun z hz ez ↦ ?_⟩,eq⟩
  exact lo z (mem_sources.mpr ⟨hz,mem_singleton.mpr (ez.trans eq)⟩)

theorem dropped_card (δ : A → Q → Q) (S : Finset Q)
    (h : Function.Injective φ) (w : List A) :
    ((dropped δ S φ w).card : ℝ) = lost δ w S := by
  have sub : keepers δ S φ w ⊆ S := filter_subset ..
  have k : (go δ S w).card = (keepers δ S φ w).card := by
    rw [← keepers_onto δ S φ w]
    exact card_image_of_injOn (keepers_inj δ S h w)
  rw [dropped,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),lost,k]

theorem dropped_grows (δ : A → Q → Q) (S : Finset Q) (φ : Q → ℕ)
    (u v : List A) : dropped δ S φ u ⊆ dropped δ S φ (u++v) := by
  intro x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨a,fun t ↦ b (mem_filter.mpr ⟨a,fun y hy e ↦ ?_⟩)⟩
  exact (mem_filter.mp t).2 y hy (by simp only [run_cat,Function.comp_apply,e])

theorem priority (Y : Finset Q) :
    ∃ φ : Q → ℕ, Function.Injective φ ∧ ∀ x ∈ Y, ∀ y, y ∉ Y → φ x < φ y := by
  let f := Fintype.equivFin Q
  let n := Fintype.card Q
  let φ (x : Q) := (f x).val + if x ∈ Y then 0 else n
  have lo (x : Q) : (f x).val < n := (f x).isLt
  refine ⟨φ,fun x y eq ↦ ?_,fun x hx y hy ↦ ?_⟩
  · apply f.injective
    apply Fin.ext
    have a := lo x
    have b := lo y
    unfold φ at eq
    split_ifs at eq <;> omega
  · simp only [φ,ite_eq_left hx,ite_eq_right hy]
    have := lo x
    omega

#print axioms dropped_card
#print axioms priority

end Cerny188.Charts
