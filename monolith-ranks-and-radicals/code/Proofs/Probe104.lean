/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Decomposition104
public import DesignBounds104

/-!
# Prepending physical words to a fixed nonconstant test
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

namespace Augmentation

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K] {δ : A → Q → Q}

/-- Irreducibility of the full mass-zero representation of the input alphabet. -/
def Irred (K : Type*) [Field K] (δ : A → Q → Q) : Prop :=
  ∀ U : Submodule K (V Q K), Invariant δ U → U = ⊥ ∨ U = ⊤

theorem diff_nonzero (K : Type*) [Field K] {x y : Q} (ne : x ≠ y) : diff K x y ≠ 0 := by
  intro e
  have j := congrArg (fun v : V Q K ↦ v.val x) e
  simp [ne.symm] at j

theorem action_comp (f g : Q → Q) (v : V Q K) :
    action K (g ∘ f) v = action K g (action K f v) := by
  by_cases q : Nonempty Q
  · obtain ⟨o⟩ := q
    rw [← expand v o]
    simp only [map_sum,map_smul,action_diff,Function.comp_apply]
  apply Subtype.ext
  funext x
  exact (q ⟨x⟩).elim

theorem action_low {f : Q → Q} (low : (Design.colours f).card ≤ 1) (v : V Q K) :
    action K f v = 0 := by
  by_cases q : Nonempty Q
  · obtain ⟨o⟩ := q
    have e (x : Q) : f x = f o := card_le_one.mp low
      _ (Design.mem_colours.mpr ⟨x,rfl⟩) _ (Design.mem_colours.mpr ⟨o,rfl⟩)
    rw [← expand v o,map_sum]
    apply sum_eq_zero
    intro x _
    rw [map_smul,action_diff,e x,diff_self,smul_zero]
  apply Subtype.ext
  funext x
  exact (q ⟨x⟩).elim

def blind (δ : A → Q → Q) (K : Type*) [Field K] (f : Q → Q) :
    Submodule K (V Q K) where
  carrier := {v | ∀ w, action K (f ∘ run δ w) v = 0}
  zero_mem' _ := map_zero _
  add_mem' hx hy w := by rw [map_add,hx w,hy w,add_zero]
  smul_mem' c x hx w := by rw [map_smul,hx w,smul_zero]

theorem blind_invariant (δ : A → Q → Q) (K : Type*) [Field K] (f : Q → Q) :
    Invariant δ (blind δ K f) := by
  intro a v h w
  rw [← action_comp]
  exact h (a::w)

theorem Irred.probe (irr : Irred K δ) {f : Q → Q}
    (large : 1 < (Design.colours f).card) {v : V Q K} (nv : v ≠ 0) :
    ∃ w : List A, action K (f ∘ run δ w) v ≠ 0 := by
  rcases irr _ (blind_invariant δ K f) with b|t
  · by_contra! a
    have h : v ∈ blind δ K f := a
    rw [b,Submodule.mem_bot] at h
    exact nv h
  obtain ⟨x,hx,y,hy,e⟩ := one_lt_card.mp large
  obtain ⟨p,rfl⟩ := Design.mem_colours.mp hx
  obtain ⟨q,rfl⟩ := Design.mem_colours.mp hy
  have a : diff K p q ∈ blind δ K f := t ▸ Submodule.mem_top
  have z : action K f (diff K p q) = 0 := a []
  rw [action_diff] at z
  exact (diff_nonzero K e z).elim

theorem Irred.simple (irr : Irred K δ) : Simple δ := by
  classical
  rintro s eq cl ⟨x,y,ne,xy⟩ a b
  by_contra no
  have sep : a ≠ b := by rintro rfl; exact no (eq.refl a)
  let f := fun z ↦ if s a z then a else b
  have large : 1 < (Design.colours f).card := by
    apply one_lt_card.mpr
    exact ⟨a,Design.mem_colours.mpr ⟨a,by simp [f,eq.refl a]⟩,b,
      Design.mem_colours.mpr ⟨b,by simp [f,no]⟩,sep⟩
  obtain ⟨w,h⟩ := irr.probe large (diff_nonzero K ne)
  have tr (v : List A) (i j : Q) (p : s i j) : s (run δ v i) (run δ v j) := by
    induction v generalizing i j with
    | nil => exact p
    | cons u v ih => exact ih _ _ (cl u i j p)
  have p := tr w x y xy
  have iff : s a (run δ w x) ↔ s a (run δ w y) :=
    ⟨fun e ↦ eq.trans e p,fun e ↦ eq.trans e (eq.symm p)⟩
  have iden : f (run δ w x) = f (run δ w y) := by simp only [f,iff]
  apply h
  rw [action_diff,Function.comp_apply,Function.comp_apply,iden,diff_self]

end Augmentation

end Cerny104

