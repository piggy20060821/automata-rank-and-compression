/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Probe104
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Data.Fintype.Powerset

/-!
# Codimension one for a congruence-simple action over a field of characteristic zero
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

namespace Augmentation

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K]
  {δ : A → Q → Q} {W : Submodule K (V Q K)}

/-- The eigenvector formulation of absence of an invariant line. -/
def NoLine (K : Type*) [Field K] (δ : A → Q → Q) : Prop :=
  ∀ v : V Q K, (∀ a, ∃ c : K, action K (δ a) v = c • v) → v = 0

theorem Simple_separation (si : Simple δ) (inv : Invariant δ W) (pr : W ≠ ⊤)
    {x y : Q} (ne : x ≠ y) : diff K x y ∉ W := by
  intro h
  let s := fun i j ↦ diff K i j ∈ W
  have eq : Equivalence s := by
    refine ⟨fun i ↦ by simp [s],?_,?_⟩
    · intro i j p
      change diff K j i ∈ W
      rw [diff_symm]
      exact W.neg_mem p
    intro i j k u v
    change diff K i k ∈ W
    rw [← diff_add i j k]
    exact W.add_mem u v
  have cl (a : A) (i j : Q) (p : s i j) : s (δ a i) (δ a j) := by
    change diff K (δ a i) (δ a j) ∈ W
    rw [← action_diff]
    exact inv a _ p
  have all := si s eq cl ⟨x,y,ne,h⟩
  apply pr
  apply top_unique
  intro v _
  rw [← expand v x]
  exact W.sum_mem (fun i _ ↦ W.smul_mem _ (all i x))

variable {φ : V Q K →ₗ[K] K}

theorem equivariant (inv : Invariant δ W) (ker : ∀ v, φ v = 0 ↔ v ∈ W)
    (one : ∃ v, φ v = 1) (a : A) :
    ∃ c : K, ∀ v, φ (action K (δ a) v) = c * φ v := by
  obtain ⟨u,p⟩ := one
  refine ⟨φ (action K (δ a) u),?_⟩
  intro v
  have w : v - φ v • u ∈ W := by
    rw [← ker]
    simp [p]
  have z := (ker _).mpr (inv a _ w)
  rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,sub_eq_zero,mul_comm] at z
  exact z

theorem centred (φ : V Q K →ₗ[K] K) (o : Q) :
    ∑ x : Q, ∑ y : Q, φ (diff K x y) = 0 := by
  have h (x y : Q) : φ (diff K x y) = φ (diff K x o) - φ (diff K y o) := by
    rw [← diff_add x o y,diff_symm y o,map_add,map_neg,sub_eq_add_neg]
  have t : (∑ x : Q, ∑ y : Q, φ (diff K x y)) =
      ∑ x : Q, ∑ y : Q, (φ (diff K x o) - φ (diff K y o)) :=
    sum_congr rfl (fun x _ ↦ sum_congr rfl (fun y _ ↦ h x y))
  rw [t]
  simp [sum_sub_distrib,← Finset.mul_sum]

theorem centred_nonzero [CharZero K] [Nonempty Q] (one : ∃ v, φ v = 1) :
    (fun x : Q ↦ ∑ y : Q, φ (diff K x y)) ≠ 0 := by
  intro e
  obtain ⟨o⟩ := ‹Nonempty Q›
  have z (i : Q) : ∑ y : Q, φ (diff K i y) = 0 := congrFun e i
  have diff_eq (x : Q) : φ (diff K x o) = 0 := by
    have j := z x
    have f (y : Q) : φ (diff K x y) = φ (diff K x o) + φ (diff K o y) := by
      rw [← map_add,diff_add]
    rw [sum_congr rfl (fun y _ ↦ f y)] at j
    rw [sum_add_distrib,z o,add_zero,sum_const,card_univ,nsmul_eq_mul] at j
    exact (mul_eq_zero.mp j).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  obtain ⟨v,hv⟩ := one
  rw [← expand v o,map_sum] at hv
  simp [diff_eq] at hv

theorem centred_eigen (si : Simple δ) (inv : Invariant δ W) (pr : W ≠ ⊤)
    (ker : ∀ v, φ v = 0 ↔ v ∈ W) (one : ∃ v, φ v = 1)
    (h : V Q K) (eq : ∀ x, h.val x = ∑ y : Q, φ (diff K x y)) (a : A) :
    ∃ c : K, action K (δ a) h = c • h := by
  obtain ⟨c,ev⟩ := equivariant inv ker one a
  have tr (x y : Q) : φ (diff K (δ a x) (δ a y)) = c * φ (diff K x y) := by
    rw [← action_diff,ev]
  have test (x y : Q) (p : φ (diff K x y) = 0) : x = y := by
    by_contra n
    exact Simple_separation si inv pr n ((ker _).mp p)
  by_cases z : c = 0
  · refine ⟨0,?_⟩
    rw [zero_smul]
    apply action_low
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨i,rfl⟩ := Design.mem_colours.mp hx
    obtain ⟨j,rfl⟩ := Design.mem_colours.mp hy
    exact test _ _ (by rw [tr,z,zero_mul])
  have inj : Function.Injective (δ a) := by
    intro x y j
    have u := tr x y
    rw [j,diff_self,map_zero] at u
    exact test _ _ ((mul_eq_zero.mp u.symm).resolve_left z)
  have bij := Finite.injective_iff_bijective.mp inj
  refine ⟨c⁻¹,?_⟩
  apply Subtype.ext
  funext y
  obtain ⟨x,rfl⟩ := bij.2 y
  have mass : h.val (δ a x) = c * h.val x := by
    rw [eq,eq,mul_sum]
    symm
    exact Fintype.sum_bijective _ bij _ _ (fun i ↦ (tr x i).symm)
  rw [action_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mass,
    inv_mul_cancel_left₀ z]
  simp_rw [inj.eq_iff]
  rw [sum_eq_single x]
  · simp
  · intro y _ n
    simp [n]
  simp

end Augmentation

end Cerny104
