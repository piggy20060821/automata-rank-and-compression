/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import CostRows167

/-!
# Two actual losses bound the preimage of every cut
-/

@[expose] public section

noncomputable section

namespace Cerny169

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
open Cerny155.Redirect Cerny156.Redirect Cerny156.Variable
open Cerny167
variable {z₀ : List A} {μ : ℝ}

/-- The first return stays in R. The second observation only needs a lower rank bound. -/
structure TwoLoss (δ : A → Q → Q) (R X : Finset Q) (v z₀ : List A) (L e c : ℕ) : Prop where
  stays : ∀ w : List A, w.length ≤ L → go δ R (w++v) ⊆ R
  first : ∀ w : List A, w.length ≤ L → R.card ≤ (go δ R (w++v)).card + e
  second : ∀ w : List A, w.length ≤ L → X.card ≤ (go δ X ((w++v)++z₀)).card + c

def CutBound (δ : A → Q → Q) (R : Finset Q) (z₀ : List A) (ρ ε : ℝ) : Prop :=
  ∀ S : Finset Q, ((sources δ R z₀ S).card:ℝ) ≤ ρ*S.card + ε

theorem precomp (δ : A → Q → Q) (R S : Finset Q) (w v : List A) :
    sources δ R w (sources δ univ v S) = sources δ R (w++v) S := by
  ext x
  simp [mem_sources,run_cat]

theorem TwoLoss.control [Nonempty Q] (sc : TransitiveAction δ)
    (z : TwoLoss δ R X v z₀ L e c) (lim : k*(Fintype.card Q-1) ≤ L)
    (pg : 0 < γ) (pr : 0 ≤ ρ)
    (gap : (Fintype.card Q:ℝ)*γ ≤ ρ*X.card-R.card)
    (steps : (R.card:ℝ) ≤ γ+k*(γ/2)) :
    CutBound δ R z₀ ρ (e+γ+ρ*c) := by
  intro S
  have balance := compare_all sc pg le_rfl pr gap steps
  let W := sources δ univ (v++z₀) S
  let U := sources δ R z₀ S
  have low (w : List A) (cost : w.length ≤ k*(Fintype.card Q-1)) :
      U.card-e ≤ (sources δ R w W).card := by
    have h := lower_sources (z.stays w (cost.trans lim)) (z.first w (cost.trans lim))
      (show U ⊆ R from filter_subset ..)
    rw [Nat.sub_le_iff_le_add]
    apply le_trans h
    apply Nat.add_le_add_right
    apply card_le_card
    intro x m
    obtain ⟨xr,q⟩ := mem_sources.mp m
    have sub := (mem_sources.mp q).2
    unfold W
    rw [precomp,← List.append_assoc]
    exact mem_sources.mpr ⟨xr,by rwa [run_cat]⟩
  have high (w : List A) (cost : w.length ≤ k*(Fintype.card Q-1)) :
      (sources δ X w W).card ≤ S.card+c := by
    unfold W
    rw [precomp,← List.append_assoc]
    exact (upper_sources (Subset.refl _) (z.second w (cost.trans lim)) S).trans
      (Nat.add_le_add_right (card_le_card inter_subset_left) _)
  have b := balance.compare low high pr
  have u : (U.card:ℝ) ≤ ((U.card-e:ℕ):ℝ)+e := by exact_mod_cast (show U.card ≤ U.card-e+e by omega)
  rw [Nat.cast_add] at b
  unfold U at *
  linarith only [u,b]

#print axioms TwoLoss.control

end Cerny169
