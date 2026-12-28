/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cooccur174

/-!
# Charging loss by co-occurrence without a factor of two
-/

@[expose] public section

noncomputable section

namespace Cerny174

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open Cerny174.Events
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {P X R S C D U V : Finset Q} {x y z : Q} {p u v w : List A} {n k h j L B T e : ℕ}
    {ρ γ θ ε a b η α : ℝ} {I : Type*} [Fintype I] {π : I → ℝ} {W : I → List A}
    {Y : I → Finset Q} {f : Q → ℝ}

/-- The real rank drop on an arbitrary set, with no reachability requirement. -/
def lost (δ : A → Q → Q) (u : List A) (S : Finset Q) : ℝ :=
  (S.card : ℝ) - (go δ S u).card

theorem lost_mono (δ : A → Q → Q) (u : List A) (h : U ⊆ V) :
    lost δ u U ≤ lost δ u V := by
  simpa only [lost,inter_eq_left.mpr h] using loss_mono δ V U u

theorem lost_union (δ : A → Q → Q) (u : List A) (d : Disjoint U V) :
    lost δ u U + lost δ u V ≤ lost δ u (U ∪ V) := by
  have e : go δ (U ∪ V) u = go δ U u ∪ go δ V u := image_union _ _
  unfold lost
  rw [e,card_union_of_disjoint d,Nat.cast_add]
  have h : (((go δ U u ∪ go δ V u).card) : ℝ) ≤
      (go δ U u).card + ((go δ V u).card : ℝ) := by exact_mod_cast card_union_le _ _
  linarith

theorem lost_insert (hx : x ∉ U) (hy : y ∈ U) (e : run δ u x = run δ u y) :
    lost δ u (insert x U) = lost δ u U + 1 := by
  have h : run δ u x ∈ go δ U u := mem_go.mpr ⟨y,hy,e.symm⟩
  have t : go δ (insert x U) u = insert (run δ u x) (go δ U u) := image_insert ..
  unfold lost
  rw [t,card_insert_of_mem h,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
  ring

theorem lost_step (hx : x ∉ U) (hy : y ∈ U) (e : run δ u x = run δ u y)
    (Z : Finset Q) : lost δ u (U ∩ Z) + ones Z x * ones Z y ≤
      lost δ u (insert x U ∩ Z) := by
  have h : U ∩ Z ⊆ insert x U ∩ Z := inter_subset_inter (subset_insert ..) le_rfl
  by_cases hx' : x ∈ Z
  · by_cases hy' : y ∈ Z
    · rw [insert_inter_of_mem hx', lost_insert (fun hy => hx (mem_inter.mp hy).1)
        (mem_inter.mpr ⟨hy,hy'⟩) e]
      simp [ones,hx',hy']
    simpa [ones,hy'] using lost_mono δ u h
  simp [ones,hx']

theorem Together.lower (hp : Law π) (hu : Together π Y η U)
    (δ : A → Q → Q) (u : List A) :
    η * lost δ u U ≤ avg π (fun i ↦ lost δ u (U ∩ Y i)) := by
  induction U using Finset.induction_on with
  | empty =>
    simp [lost,go,hp.constant]
  | @insert x U hx ih =>
    have h' : Together π Y η U := fun _ hy _ hz ne =>
      hu (mem_insert_of_mem hy) (mem_insert_of_mem hz) ne
    have le := ih h'
    by_cases h : run δ u x ∈ go δ U u
    · obtain ⟨y,hy,e⟩ := mem_go.mp h
      have t := hp.mono (fun i ↦ lost_step hx hy e.symm (Y i))
      rw [avg_add] at t
      have o : η < both π Y x y := hu (mem_insert_self ..) (mem_insert_of_mem hy)
        (by rintro rfl; contradiction)
      rw [lost_insert hx hy e.symm,mul_add,mul_one]
      exact (add_le_add le o.le).trans t
    · have t : lost δ u (insert x U) = lost δ u U := by
        have s : go δ (insert x U) u = insert (run δ u x) (go δ U u) := image_insert ..
        unfold lost
        rw [s,card_insert_of_notMem h,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_add]
        ring
      rw [t]
      exact le.trans (hp.mono (fun i ↦ lost_mono δ u
        (inter_subset_inter (subset_insert ..) le_rfl)))

end Cerny174
