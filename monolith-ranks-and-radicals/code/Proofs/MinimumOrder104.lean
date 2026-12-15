/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Hyperplane104

/-!
# The five-state lower bound without any restriction on the action or the alphabet beyond simplicity
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset Module

namespace Augmentation

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K]
  {δ : A → Q → Q} {W : Submodule K (V Q K)}

theorem NoLine.dim (nl : NoLine K δ) (inv : Invariant δ W) (b : W ≠ ⊥) :
    2 ≤ finrank K W := by
  have p : 0 < finrank K W := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr b)
  by_contra! low
  obtain ⟨v,h,nv⟩ := (Submodule.ne_bot_iff _).mp b
  let u : W := ⟨v,h⟩
  have e : u ≠ 0 := fun z ↦ nv (congrArg Subtype.val z)
  have z := (finrank_eq_one_iff_of_nonzero' u e).mp (by omega : finrank K W = 1)
  apply nv
  apply nl v
  intro a
  obtain ⟨c,r⟩ := z ⟨action K (δ a) v,inv _ _ h⟩
  exact ⟨c,congrArg Subtype.val r.symm⟩

theorem NoLine.codim [CharZero K] [Nonempty Q] (nl : NoLine K δ) (si : Simple δ)
    (inv : Invariant δ W) (pr : W ≠ ⊤) : 2 ≤ finrank K ((V Q K) ⧸ W) := by
  have p := W.finrank_quotient_add_finrank
  have b := Submodule.finrank_lt pr
  by_contra! l
  have q : finrank K (V Q K ⧸ W) = finrank K K := by
    rw [finrank_self]
    omega
  let e := LinearEquiv.ofFinrankEq (V Q K ⧸ W) K q
  let φ := e.toLinearMap.comp W.mkQ
  have ker (v : V Q K) : φ v = 0 ↔ v ∈ W := by
    change e (W.mkQ v) = 0 ↔ _
    rw [e.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have onto : Function.Surjective φ := e.surjective.comp W.mkQ_surjective
  obtain ⟨o⟩ := ‹Nonempty Q›
  let v : V Q K := ⟨fun x ↦ ∑ y : Q, φ (diff K x y),centred φ o⟩
  have line := nl v (centred_eigen si inv pr ker (onto 1) v (fun _ ↦ rfl))
  exact centred_nonzero (onto 1) (congrArg Subtype.val line)

theorem min_order [CharZero K] [Nonempty Q] (si : Simple δ) (nl : NoLine K δ)
    (red : ¬ Irred K δ) : 5 ≤ Fintype.card Q := by
  unfold Irred at red
  push Not at red
  obtain ⟨S,inv,b,t⟩ := red
  have a := nl.dim inv b
  have h := nl.codim si inv t
  have p := S.finrank_quotient_add_finrank
  obtain ⟨o⟩ := ‹Nonempty Q›
  have notAll : aug Q K ≠ ⊤ := by
    intro e
    have v : (fun x : Q ↦ if x = o then (1 : K) else 0) ∈ aug Q K := by
      rw [e]
      exact Submodule.mem_top
    change (∑ x : Q, if x = o then (1 : K) else 0) = 0 at v
    simp at v
  have d := Submodule.finrank_lt notAll
  rw [finrank_pi] at d
  change finrank K (V Q K) < Fintype.card Q at d
  omega

end Augmentation

#print axioms Augmentation.min_order

end Cerny104

