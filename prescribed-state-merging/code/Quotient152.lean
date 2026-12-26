/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Directions152

/-!
# A stable space surjecting onto the cokernel contains the kernel
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r : ℕ} {b ε : ℝ}

open Module

theorem kernel_compare {U W : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] [AddCommGroup W] [Module ℝ W]
    {L J : U →ₗ[ℝ] W} (i : L.ker ≤ J.ker) (s : L.range ≤ J.range) :
    J.ker ≤ L.ker := by
  by_contra bad
  have h := Submodule.finrank_lt_finrank_of_lt (show L.ker < J.ker from ⟨i,bad⟩)
  have l := Submodule.finrank_mono s
  have a := LinearMap.finrank_range_add_finrank_ker L
  have b := LinearMap.finrank_range_add_finrank_ker J
  omega

theorem kernel_lift {I : Finset (Finset Q)} {W : Submodule ℝ (Q → ℝ)}
    (gen : zone δ S ≤ chosen (key δ S a).range I)
    (cls : ∀ f ∈ W, f ∘ δ a ∈ W)
    (rep : ∀ C ∈ I, ∃ g ∈ W, ones C - g ∈ (key δ S a).range)
    {f : Q → ℝ} (m : f ∈ zone δ S) (o : Away δ a f) : f ∈ W := by
  have g : zone δ S ≤ W ⊔ (key δ S a).range := by
    refine gen.trans (chosen_le le_sup_right ?_)
    intro C c
    obtain ⟨v,h,j⟩ := rep C c
    exact Submodule.mem_sup.mpr ⟨v,h,_,j,add_sub_cancel _ _⟩
  let L := W.mkQ.comp (zone δ S).subtype
  let J := W.mkQ.comp (key δ S a)
  have k : L.ker ≤ J.ker := by
    intro x l
    change W.mkQ (x : Q → ℝ) = 0 at l
    exact (Submodule.Quotient.mk_eq_zero W).mpr (cls x
      ((Submodule.Quotient.mk_eq_zero W).mp l))
  have r : L.range ≤ J.range := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,h,_,⟨z,rfl⟩,e⟩ := Submodule.mem_sup.mp (g x.property)
    refine ⟨z,?_⟩
    change W.mkQ (key δ S a z) = W.mkQ (x : Q → ℝ)
    rw [← e,map_add,show W.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero W).mpr h,zero_add]
  apply (Submodule.Quotient.mk_eq_zero W).mp
  apply (show (⟨f,m⟩ : zone δ S) ∈ J.ker → (⟨f,m⟩ : zone δ S) ∈ L.ker
    from fun h ↦ kernel_compare k r h)
  change W.mkQ (key δ S a ⟨f,m⟩) = 0
  rw [show key δ S a ⟨f,m⟩ = 0 from funext o.on_key,map_zero]

#print axioms kernel_lift

end Cerny152
