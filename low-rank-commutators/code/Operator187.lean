/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import UniformTrade187

/-!
# The bounded-rank condition in terms of linear operators
-/

@[expose] public section

noncomputable section

namespace Cerny187

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet Cerny179.Mark
open scoped Classical

open Cerny177.Waves Cerny180.Thin

open Exchange Slide

open Cerny177.Short Cerny180.Bridge

namespace Low

universe uQ uA uI
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p r z : List A} {P Y X D : Finset Q} {L h m H : ℕ} {x y i : Q}
    {μ : Law A} {β κ ξ ε τ : ℝ} {I : Type uI}
variable {R a b t : List A} {U : Q → Fin m → ℝ}
variable {k : ℕ}

open Module

def pull (δ : A → Q → Q) (a : List A) : (Q → ℝ) →ₗ[ℝ] (Q → ℝ) :=
  { toFun := fun f i ↦ f (run δ a i)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

omit [DecidableEq Q] in
theorem represent {V : Submodule ℝ (Q → ℝ)} (h : finrank ℝ V ≤ k) :
    ∃ U : Q → Fin k → ℝ, ∀ f ∈ V, ∃ e : Fin k → ℝ, ∀ i, f i = U i ⬝ᵥ e := by
  let B := finBasis ℝ V
  let j := Fin.castLEEmb h
  let u := fun i : Q ↦ fun s ↦ (B s).val i
  let U := fun i ↦ Function.extend j (u i) 0
  refine ⟨U,?_⟩
  intro f hf
  let g : V := ⟨f,hf⟩
  let p := fun s ↦ B.repr g s
  let e := Function.extend j p 0
  refine ⟨e,fun i ↦ ?_⟩
  have eq := congrArg (fun w : V ↦ w.val i) (B.sum_repr g)
  rw [Submodule.coe_sum,Finset.sum_apply] at eq
  rw [dotProduct]
  refine eq.symm.trans (Fintype.sum_of_injective j j.injective _ _ ?_ ?_)
  · intro s none
    rw [show U i s = 0 from Function.extend_apply' _ _ _ none,zero_mul]
  intro s
  rw [show U i (j s) = u i s from j.injective.extend_apply _ _ _,
    show e (j s) = p s from j.injective.extend_apply _ _ _,mul_comm]
  rfl

omit [DecidableEq Q] in
theorem by_rank : Small δ a b k ↔
    finrank ℝ (LinearMap.range (pull δ a - pull δ b)) ≤ k := by
  constructor
  · rintro ⟨U,fac⟩
    let D : (Fin k → ℝ) →ₗ[ℝ] (Q → ℝ) :=
      { toFun := fun e i ↦ U i ⬝ᵥ e
        map_add' := fun e f ↦ funext fun _ ↦ dotProduct_add ..
        map_smul' := fun c e ↦ funext fun _ ↦ dotProduct_smul .. }
    have inc : LinearMap.range (pull δ a - pull δ b) ≤ LinearMap.range D := by
      rintro _ ⟨f,rfl⟩
      obtain ⟨e,eq⟩ := fac f
      exact ⟨e,funext fun i ↦ (eq i).symm⟩
    exact (Submodule.finrank_mono inc).trans
      (D.finrank_range_le.trans (by rw [finrank_pi,Fintype.card_fin]))
  intro h
  obtain ⟨U,rep⟩ := represent h
  exact ⟨U,fun f ↦ rep _ ⟨f,rfl⟩⟩

omit [DecidableEq Q] [Fintype Q] in
theorem cat (δ : A → Q → Q) (a b : List A) :
    pull δ (a++b) = (pull δ a).comp (pull δ b) := by
  ext f i
  change f (run δ (a++b) i) = f (run δ b (run δ a i))
  rw [run_cat,Function.comp_apply]

def BoundedBracket (k : ℕ) : ClassTest.{uQ,uA} :=
  fun _ A _ _ δ _ ↦ ∀ a b : A,
    finrank ℝ (LinearMap.range ((pull δ [a]).comp (pull δ [b]) -
      (pull δ [b]).comp (pull δ [a]))) ≤ k

theorem bounded_bracket (k : ℕ) : Entire (BoundedBracket.{uQ,uA} k) := by
  intro l lp
  obtain ⟨N,ok⟩ := commutators.{uQ,uA} k l lp
  refine ⟨N,?_⟩
  intro Q A i j δ z h big
  apply ok δ z _ big
  intro a b
  apply by_rank.mpr
  have u := h a b
  rw [← cat,← cat] at u
  exact u

#print axioms bounded_bracket

end Low

end Cerny187
