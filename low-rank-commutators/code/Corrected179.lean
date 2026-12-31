/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import FiniteWindow179

/-!
# Exact constraints on an arbitrary bounded set of physical states
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

omit [Fintype Q] [DecidableEq Q] in
theorem encode_sum (a : ↥S ≃ Fin m) (f : Q → ℝ) :
    (∑ i ∈ S, f i) = ∑ i : Fin m, f (a.symm i).val := by
  rw [← sum_attach]
  exact Fintype.sum_equiv a (fun i ↦ f i.val) (fun i ↦ f (a.symm i).val)
    (fun i ↦ by rw [Equiv.symm_apply_apply])

structure Corrected (Λ : Finset ℝ) (ρ : ℝ) (S : Finset Q) (g g' : Q → ℝ) : Prop where
  nn : 0 ≤ g'
  supp : ∀ i ∉ S, g' i = 0
  transfer : ∀ D : Q → ℝ, (∀ i ∈ S, D i ∈ Λ) → ∀ c ∈ Λ,
    (∑ z ∈ S, g z * D z) ≤ c+ρ → reading g' D ≤ c

theorem Precise.correct (a : Precise S.card Λ ρ) (nn : 0 ≤ g) (small : ∀ i, g i ≤ 2) :
    ∃ g', Corrected Λ ρ S g g' := by
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let u : Box S.card := fun j ↦
    ⟨g (e.symm j).val,nn _,small _⟩
  obtain ⟨v,hv⟩ := a u
  let g' (i : Q) := if hi : i ∈ S then (v (e ⟨i,hi⟩)).val else 0
  have dark (i : Q) (hi : i ∉ S) : g' i = 0 := by simp [g',hi]
  refine ⟨g',?_,dark,?_⟩
  · intro i
    change 0 ≤ g' i
    unfold g'
    split
    · exact (v _).property.1
    exact le_rfl
  intro D mem c hc bound
  have use := hv (fun j ↦ D (e.symm j).val)
    (fun j ↦ mem _ (e.symm j).property) c hc
  have eq : reading g' D = ∑ z ∈ S, g' z * D z := by
    symm
    apply sum_subset (subset_univ _)
    intro z _ out
    rw [dark _ out,zero_mul]
  rw [eq,encode_sum e]
  rw [encode_sum e] at bound
  have l := use bound
  simpa only [g',dite_eq_left (Subtype.property _),Subtype.coe_eta,Equiv.apply_symm_apply] using l

omit [DecidableEq Q] in
theorem Corrected.equal (a : Corrected Λ ρ S g g') (hz : (0:ℝ) ∈ Λ)
    (color : ∀ i ∈ S, D i ∈ Λ) (opp : ∀ i ∈ S, -D i ∈ Λ)
    (bound : |∑ i ∈ S, g i * D i| ≤ ρ) : reading g' D = 0 := by
  obtain ⟨left,right⟩ := abs_le.mp bound
  have hi := a.transfer D color 0 hz (by rw [zero_add]; exact right)
  have lo := a.transfer (fun i ↦ -D i) opp 0 hz (by
    simp only [mul_neg,sum_neg_distrib,zero_add]
    exact neg_le.mp left)
  simp only [reading,mul_neg,sum_neg_distrib] at lo
  exact le_antisymm hi (neg_nonpos.mp lo)

#print axioms Precise.correct
#print axioms Corrected.equal

end Cerny179.Priced
