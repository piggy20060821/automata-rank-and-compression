/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Commutant104

/-!
# Complementary invariant subspaces in a congruence-simple automaton
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

namespace Augmentation

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K]
variable {δ : A → Q → Q} {U W : Submodule K (V Q K)}

def Invariant (δ : A → Q → Q) (U : Submodule K (V Q K)) :=
  ∀ a v, v ∈ U → action K (δ a) v ∈ U

theorem projection_commutes (p : IsCompl U W) (u : Invariant δ U) (w : Invariant δ W) :
    Commutes δ (U.projection W p) := by
  intro a v
  let x := U.projection W p v
  let y := W.projection U p.symm v
  have ex : x ∈ U := Submodule.projection_apply_mem p v
  have ey : y ∈ W := Submodule.projection_apply_mem p.symm v
  have e : x + y = v := Submodule.projection_add_projection_eq_self p v
  rw [← e,map_add,map_add,Submodule.projection_apply_of_mem_left p (u _ _ ex),
    Submodule.projection_apply_of_mem_right p (w _ _ ey),add_zero]
  rw [e]

omit [DecidableEq Q] in
theorem projection_nonscalar (p : IsCompl U W) (u : U ≠ ⊥) (w : W ≠ ⊥) :
    Nonscalar (U.projection W p) := by
  rintro ⟨l,hl⟩
  obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp w
  have hv' := hl v
  rw [Submodule.projection_apply_of_mem_right p hv] at hv'
  have l0 := (smul_eq_zero.mp hv'.symm).resolve_right nv
  obtain ⟨x,hx,nx⟩ := (Submodule.ne_bot_iff _).mp u
  have hx' := hl x
  rw [Submodule.projection_apply_of_mem_left p hx,l0,zero_smul] at hx'
  exact nx hx'

/-- Two actual invariant summands suffice. The statement assumes neither a
cyclic letter, nor any hypothesis about singular ranks or a local group. -/
theorem decomposable_rank [Nonempty Q] (si : Simple δ) (sync : Sync δ)
    (p : IsCompl U W) (u : Invariant δ U) (w : Invariant δ W)
    (hu : U ≠ ⊥) (hw : W ≠ ⊥) (k : ℕ) (hk : k < Fintype.card Q) :
    ∃ v : List A, v.length ≤ tri (min ((Fintype.card Q-1)/2) ((k+1)/2)) ∧
      rk δ v + k ≤ Fintype.card Q :=
  simple_commuting_rank si sync (projection_commutes p u w) (projection_nonscalar p hu hw) k hk

theorem decomposable_reset [Nonempty Q] (si : Simple δ) (sync : Sync δ)
    (p : IsCompl U W) (u : Invariant δ U) (w : Invariant δ W)
    (hu : U ≠ ⊥) (hw : W ≠ ⊥) :
    ∃ v : List A, v.length ≤ tri ((Fintype.card Q-1)/2) ∧
      ∀ x y, run δ v x = run δ v y :=
  simple_commuting_reset si sync (projection_commutes p u w) (projection_nonscalar p hu hw)

end Augmentation

#print axioms Augmentation.decomposable_rank
#print axioms Augmentation.decomposable_reset

end Cerny104

