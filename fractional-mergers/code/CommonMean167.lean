/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Batch167

/-!
# A common distribution on guarded returns for every test of a fixed initial set
-/

@[expose] public section

noncomputable section

namespace Cerny167

open Finset Cerny104 Cerny105
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E R : Finset Q} {x y z : Q} {u v w p : List A}
    {n m k h d H L B J K D T N M j s i c e g a t l r q U : ℕ}
open Cerny110 Cerny123 Cerny137 Cerny149
variable {f b f' b' : Q → ℝ} {γ ε ρ : ℝ}
    {I Z : Type*} [Fintype I] [Fintype Z] {π : I → ℝ} {σ : Z → ℝ}
    {W : I → List A} {V : Z → List A}

/-- The word begins with a copy of p, makes h guarded excursions,
and finally runs v in full. -/
def Excursion (p v : List A) (B h : ℕ) (w : List A) : Prop :=
  ∃ u, Guard p B h u ∧ w = p ++ u ++ v

theorem trip [Nonempty Q] (sc : TransitiveAction δ)
    (hf : 0 ≤ f) (hb : 0 ≤ b) (pg : 0 < γ)
    (gap : (Fintype.card Q:ℝ)*γ ≤ mass f - mass b)
    (fit : j*(Fintype.card Q-1) + p.length ≤ B) (h : ℕ) (v : List A) :
    Batch δ f b γ (h*j) (Excursion p v B h) := by
  have start : Batch δ f b γ 0 (fun w ↦ w = p) :=
    Batch.force δ hf hb rfl (Or.inr rfl)
  have phase := start.seq (k:=h*j) (C₁:=Guard p B h)
    (C₂:=fun x ↦ ∃ u, Guard p B h u ∧ x = p ++ u) pg
    (fun _ _ a c d ↦ Batch.guarded sc a c pg (gap.trans d.ge) fit h)
    (fun _ y eq g ↦ ⟨y,g,by rw [eq]⟩)
  rw [Nat.zero_add] at phase
  apply phase.seq (k:=0) (C₁:=fun w ↦ w = v) pg
    (fun _ _ a c _ ↦ Batch.force δ a c rfl (Or.inr rfl))
  rintro x y ⟨u,q,rfl⟩ rfl
  exact ⟨u,q,rfl⟩

/-- The imbalance bound holds for every test after a *single* law has been chosen. -/
theorem common_mean [Nonempty Q] (sc : TransitiveAction δ)
    (pg : 0 < γ) (pr : 0 ≤ ρ)
    (gap : (Fintype.card Q:ℝ)*γ ≤ ρ*X.card - R.card)
    (fit : j*(Fintype.card Q-1) + p.length ≤ B)
    (steps : (R.card:ℝ) ≤ γ + ((h*j:ℕ):ℝ)*(γ/2)) (v : List A) :
    ∃ (I : Type uQ) (_ : Fintype I) (π : I → ℝ) (W : I → List A),
      Law π ∧ (∀ i, Excursion p v B h (W i)) ∧ ∀ S : Finset Q,
      avg π (fun i ↦ ((sources δ R (W i) S).card:ℝ)) ≤
        ρ * avg π (fun i ↦ ((sources δ X (W i) S).card:ℝ)) + γ := by
  have hgap : (Fintype.card Q:ℝ)*γ ≤ mass (ρ • ones X) - mass (ones R) := by
    rwa [mass_smul,mass_ones,mass_ones]
  obtain ⟨I,_,π,W,f',b',hπ,c,hf,hb,_,g,z⟩ :=
    trip sc (smul_nonneg pr (ones_nonneg X)) (ones_nonneg R) pg hgap fit h v
  have small : mass b' ≤ γ := by
    rcases g with a|a
    · exact a
    rw [mass_ones] at a
    linarith
  refine ⟨I,inferInstance,π,W,hπ,c,fun S ↦ ?_⟩
  have bound : ∑ y ∈ S, (b'-f') y ≤ γ := by
    refine le_trans (sum_le_sum (g:=b') (fun x _ ↦ sub_le_self _ (hf x))) ?_
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun y _ _ ↦ hb y).trans small
  rw [z] at bound
  simp only [mean_sub,mean_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sum_sub_distrib,← mul_sum,count_mean] at bound
  linarith

#print axioms common_mean

end Cerny167
