/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MinimumHub132
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# A functional graph with one component, including all trees above its cycle
-/

@[expose] public section

noncomputable section

namespace Cerny133

open Finset Function Cerny104 Cerny105 Cerny106 Cerny132

variable {Q A : Type*} [Fintype Q] {δ : A → Q → Q}
    {σ : Q → Q} {a : A} {x y z : Q} {t u v w : List A} {S T : Finset Q}
    {r i j k K q e B n m : ℕ}

/-- Every pair of forward orbits intersects, with possibly unequal times. -/
def OneCluster (σ : Q → Q) : Prop := ∀ x y : Q, ∃ i j : ℕ, σ^[i] x = σ^[j] y

def loopSet (σ : Q → Q) : Finset Q := by
  classical
  exact univ.filter (· ∈ periodicPts σ)

theorem in_loop : x ∈ loopSet σ ↔ x ∈ periodicPts σ := by
  classical
  simp [loopSet]

theorem loop_next (hx : x ∈ loopSet σ) : σ x ∈ loopSet σ := by
  obtain ⟨d,g,h⟩ := mem_periodicPts.mp (in_loop.mp hx)
  exact in_loop.mpr (mk_mem_periodicPts g h.apply)

theorem loop_pow (hx : x ∈ loopSet σ) (i : ℕ) : σ^[i] x ∈ loopSet σ := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [iterate_succ_apply']
    exact loop_next ih

theorem loop_return (hx : x ∈ loopSet σ) (i : ℕ) : ∃ j : ℕ, σ^[j] (σ^[i] x) = x := by
  obtain ⟨d,g,h⟩ := mem_periodicPts.mp (in_loop.mp hx)
  refine ⟨i*d-i,?_⟩
  rw [← iterate_add_apply,Nat.sub_add_cancel (Nat.le_mul_of_pos_right i g)]
  exact h.const_mul i

theorem later (hx : σ^[i] x ∈ loopSet σ) (h : i ≤ j) : σ^[j] x ∈ loopSet σ := by
  have b := loop_pow hx (j-i)
  rwa [← iterate_add_apply,Nat.sub_add_cancel h] at b

theorem enters_of_repeat (h : i < j) (e : σ^[i] x = σ^[j] x) :
    σ^[i] x ∈ loopSet σ := by
  apply in_loop.mpr
  apply mk_mem_periodicPts (Nat.sub_pos_of_lt h)
  change σ^[j-i] (σ^[i] x) = σ^[i] x
  rw [← iterate_add_apply,Nat.sub_add_cancel h.le,e]

variable [DecidableEq Q]

theorem entered (σ : Q → Q) (x : Q) :
    σ^[Fintype.card Q - (loopSet σ).card] x ∈ loopSet σ := by
  let d := Fintype.card Q - (loopSet σ).card
  by_contra bad
  have outSide (i : ℕ) (h : i ∈ range (d+1)) : σ^[i] x ∉ loopSet σ :=
    fun a ↦ bad (later a (Nat.le_of_lt_succ (mem_range.mp h)))
  have size : (range (d+1)).card ≤ (univ \ loopSet σ).card := by
    apply card_le_card_of_injOn (fun i ↦ σ^[i] x)
    · exact fun i hi ↦ mem_sdiff.mpr ⟨mem_univ _,outSide i hi⟩
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact (outSide i hi (enters_of_repeat h eq)).elim
    · exact h
    exact (outSide j hj (enters_of_repeat h eq.symm)).elim
  rw [card_range,card_sdiff_of_subset (subset_univ _),card_univ] at size
  exact (Nat.not_succ_le_self d) size

theorem loop_ne [Nonempty Q] (σ : Q → Q) : (loopSet σ).Nonempty :=
  ⟨_,entered σ (Classical.arbitrary Q)⟩

omit [DecidableEq Q] in
theorem OneCluster.reach (H : OneCluster σ) (hy : y ∈ loopSet σ) (x : Q) :
    ∃ i : ℕ, σ^[i] x = y := by
  obtain ⟨i,j,e⟩ := H x y
  obtain ⟨k,q⟩ := loop_return hy j
  exact ⟨k+i,by rw [iterate_add_apply,e,q]⟩

theorem OneCluster.period (H : OneCluster σ) (hx : x ∈ loopSet σ) :
    minimalPeriod σ x = (loopSet σ).card := by
  have e : (range (minimalPeriod σ x)).image (fun i ↦ σ^[i] x) = loopSet σ := by
    ext y
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact loop_pow hx j
    intro hy
    obtain ⟨i,rfl⟩ := H.reach hy x
    exact mem_image.mpr ⟨i % minimalPeriod σ x,mem_range.mpr
      (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (in_loop.mp hx))),
      iterate_mod_minimalPeriod_eq⟩
  have f : Set.InjOn (fun i ↦ σ^[i] x) ↑(range (minimalPeriod σ x)) :=
    fun _ hi _ hj eq ↦ (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp hi) (mem_range.mp hj)).mp eq
  rw [← e,card_image_iff.mpr f,card_range]

theorem OneCluster.exact_period (H : OneCluster σ) (hx : x ∈ loopSet σ) :
    σ^[(loopSet σ).card] x = x := by
  rw [← H.period hx,iterate_minimalPeriod]

theorem OneCluster.unique (H : OneCluster σ) (hx : x ∈ loopSet σ)
    (hi : i < (loopSet σ).card) (hj : j < (loopSet σ).card) :
    σ^[i] x = σ^[j] x ↔ i = j :=
  iterate_eq_iterate_iff_of_lt_minimalPeriod (hi.trans_eq (H.period hx).symm)
    (hj.trans_eq (H.period hx).symm)

end Cerny133
