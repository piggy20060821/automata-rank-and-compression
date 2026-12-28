/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PhysicalCycle191
public import LocalUniform177

/-!
# Closed subsets cannot create new cycles
-/

@[expose] public section

noncomputable section

namespace Cerny191.Two

open Function Finset Cerny104 Cerny105 Cerny110
open scoped Classical

open Cerny177.Short

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S : Finset Q} {u v w z a p : List A} {K L b l n : ℕ} {α β h e : ℝ}

open Cerny177.Quiet

omit [Fintype Q] in
theorem lift_cycle (cl : Closed δ S) {U : Finset (↥S)}
    (cycle : Cycle (localAction cl) a U) : Cycle δ a (U.image Subtype.val) := by
  refine ⟨cycle.live.image _,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,cycle.stay _ hy,local_run cl a y⟩
  intro x hx y hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  obtain ⟨i,li,h⟩ := cycle.reach s hs t ht
  refine ⟨i,by rwa [card_image_of_injective _ Subtype.val_injective],?_⟩
  exact (local_run cl _ s).symm.trans (congrArg Subtype.val h)

theorem local_circuits (cl : Closed δ S) (a : List A) :
    (circuits (run (localAction cl) a)).card ≤ (circuits (run δ a)).card := by
  refine card_le_card_of_injOn (fun T => T.image Subtype.val) ?_ ?_
  · intro T hT
    exact mem_circuits.mpr (lift_cycle cl (mem_circuits.mp hT))
  intro X _ Y _ eq
  exact image_injective Subtype.val_injective eq

theorem physical_restricted (b : ℕ) : Restricted (physical.{uQ,uA} b) := by
  intro Q A _ _ δ z ok S cl
  obtain ⟨a,len,size⟩ := ok
  exact ⟨a,len,(local_circuits cl a).trans size⟩

#print axioms physical_restricted

end Cerny191.Two
