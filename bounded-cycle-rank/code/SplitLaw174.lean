/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import CommonLoss174

/-!
# Simultaneous two-colour loss control on actual words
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

theorem Together.price (st : Stable δ π Y θ) (hp : Law π) (d : Disjoint U V)
    (hu : Together π Y η U) (hv : Together π Y η V) (u : List A) :
    η * (lost δ u U + lost δ u V) ≤ θ * u.length := by
  rw [mul_add]
  refine (add_le_add (hu.lower hp δ u) (hv.lower hp δ u)).trans ?_
  rw [← avg_add]
  refine le_trans (hp.mono ?_) (st u)
  intro i
  have sep : Disjoint (U ∩ Y i) (V ∩ Y i) :=
    d.mono inter_subset_left inter_subset_left
  exact (lost_union δ u sep).trans
    (lost_mono δ u (union_subset inter_subset_right inter_subset_right))

theorem split_law (st : Stable δ π Y θ) (hp : Law π) (lo : ∀ x ∈ S, a ≤ hit π Y x)
    (small : (2*(h:ℝ)+1)*(1-2*a+2*η) < 1) (ha : 0 ≤ α) (hn : α^h*S.card < 1)
    (hw : ∀ x ∈ S, 0 ≤ f x) :
    ∃ U V : Finset Q, U ⊆ S ∧ V ⊆ S ∧ Disjoint U V ∧
      α*(∑ y ∈ S, f y) ≤ (∑ y ∈ U, f y) + (∑ y ∈ V, f y) ∧
      ∀ u : List A, η * (lost δ u U + lost δ u V) ≤ θ * u.length := by
  obtain ⟨U,V,hu,hv,d,qu,qv,m⟩ := two_together hp lo small ha hn hw
  exact ⟨U,V,hu,hv,d,m,qu.price st hp d qv⟩

theorem lost_nonneg (δ : A → Q → Q) (u : List A) (U : Finset Q) :
    0 ≤ lost δ u U := sub_nonneg.mpr (Nat.cast_le.mpr (go_le ..))

theorem split_card (st : Stable δ π Y θ) (hp : Law π) (lo : ∀ x ∈ S, a ≤ hit π Y x)
    (small : (2*(h:ℝ)+1)*(1-2*a+2*η) < 1) (ha : 0 ≤ α) (hn : α^h*S.card < 1)
    (he : 0 < η) :
    ∃ U V : Finset Q, U ⊆ S ∧ V ⊆ S ∧ Disjoint U V ∧
      α*S.card ≤ (U.card : ℝ) + V.card ∧ Hard δ U (θ/η) ∧ Hard δ V (θ/η) ∧
      ∀ u : List A, η * (lost δ u U + lost δ u V) ≤ θ * u.length := by
  obtain ⟨U,V,hu,hv,d,m,l⟩ := split_law st hp lo small ha hn (f := fun _ => 1)
    (fun _ _ => zero_le_one)
  have lt (u : List A) : lost δ u U + lost δ u V ≤ θ/η * u.length := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he,mul_comm]
    exact l u
  exact ⟨U,V,hu,hv,d,by simpa using m,
    fun u ↦ le_trans (le_add_of_nonneg_right (lost_nonneg δ u V)) (lt u),
    fun u ↦ le_trans (le_add_of_nonneg_left (lost_nonneg δ u U)) (lt u),l⟩

#print axioms split_law
#print axioms split_card

end Cerny174
