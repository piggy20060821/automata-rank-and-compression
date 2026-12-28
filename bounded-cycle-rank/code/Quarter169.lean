/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import EqualMass169

/-!
# Reducing the discrepancy fourfold at a uniform quadratic price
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
variable {G P Df Nf g₁ g₂ : Q → ℝ} {η θ ξ ψ : ℝ}

def Closer (δ : A → Q → Q) (f G : Q → ℝ) (L : ℕ) (ε : ℝ) :=
  ∃ (I : Type uQ) (_ : Fintype I) (π : I → ℝ) (W : I → List A),
    Law π ∧ (∀ i, (W i).length ≤ L) ∧ Gap (mean δ π W f) (mean δ π W G) ε

theorem Gap.hold (z : Gap f G ε) (δ : A → Q → Q) (L : ℕ) : Closer δ f G L ε := by
  refine ⟨Option Q,inferInstance,point none,fun _ ↦ [],point_law none,fun _ ↦ by simp,?_⟩
  have eq (f : Q → ℝ) : mean δ (point (none : Option Q)) (fun _ ↦ []) f = f := by
    funext x
    simp only [mean,act_nil,(point_law (none : Option Q)).constant]
  rwa [eq,eq]

theorem Closer.lift {I : Type uQ} [Fintype I] {π : I → ℝ} {W : I → List A}
    (z : Closer δ (mean δ π W f) (mean δ π W G) L ε)
    (hp : Law π) (time : ∀ i, (W i).length ≤ k) :
    Closer δ f G (k+L) ε := by
  obtain ⟨Z,_,σ,V,hs,l,a⟩ := z
  refine ⟨I×Z,inferInstance,product π σ,fun ij ↦ W ij.1 ++ V ij.2,product_law hp hs,?_,?_⟩
  · intro ij
    rw [List.length_append]
    exact Nat.add_le_add (time _) (l _)
  rwa [mean_concat,mean_concat]

theorem improve [Nonempty Q] (sc : TransitiveAction δ)
    (hp : 0 ≤ P) (hn : 0 ≤ Nf) (massEq : mass P = mass Nf)
    (eq : f-G = P-Nf) (step : 0 < γ)
    (room : (Fintype.card Q:ℝ)*γ ≤ ε)
    (bill : mass P ≤ ε + (k:ℝ)*(γ/2)) :
    Closer δ f G (k*(Fintype.card Q-1)) ε := by
  induction k generalizing P Nf f G with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero] at bill
    exact Gap.hold ⟨P,Nf,hp,hn,massEq,bill,eq⟩ _ _
  | succ k ih =>
    by_cases small : mass P ≤ ε
    · exact Gap.hold ⟨P,Nf,hp,hn,massEq,small,eq⟩ _ _
    have ample := room.trans (le_of_not_ge small)
    have only : γ ≤ mass P :=
      le_trans (le_mul_of_one_le_left step.le
        (by exact_mod_cast Fintype.card_pos : (1:ℝ) ≤ Fintype.card Q)) ample
    have gap : (Fintype.card Q:ℝ)*γ ≤ mass Nf - mass (0 : Q → ℝ) := by
      rw [← massEq]
      simpa [mass] using ample
    obtain ⟨x,rich⟩ := rich_source (show (0 : Q → ℝ) ≤ 0 by rfl) gap
    choose V cost reach using fun y ↦ sc.short x y
    let W : Option Q → List A := fun i ↦ i.elim [] V
    let r := weights γ P none • P
    have hπ := weights_law step hp
    have hp₁ : 0 ≤ mean δ (weights γ P) W P - r := sub_nonneg.mpr (held step hp rfl)
    have hn₁ : 0 ≤ mean δ (weights γ P) W Nf - r :=
      sub_nonneg.mpr (supply step hn hp rich reach)
    have eq₁ : mean δ (weights γ P) W f - mean δ (weights γ P) W G =
        (mean δ (weights γ P) W P-r) - (mean δ (weights γ P) W Nf-r) := by
      rw [← mean_sub,eq,mean_sub,sub_sub_sub_cancel_right]
    have mass₁ : mass (mean δ (weights γ P) W P-r) =
        mass (mean δ (weights γ P) W Nf-r) := by
      rw [mass_sub,mass_sub,mean_mass hπ,mean_mass hπ,massEq]
    have fe : mass (mean δ (weights γ P) W P-r) ≤ ε+(k:ℝ)*(γ/2) := by
      rw [mass_sub,mean_mass hπ]
      rw [Nat.cast_succ,add_mul,one_mul] at bill
      linarith only [bill,show γ/2 ≤ mass r from gain step only]
    rw [Nat.succ_mul,Nat.add_comm]
    refine (ih hp₁ hn₁ mass₁ eq₁ fe).lift hπ ?_
    rintro (_|y)
    · exact Nat.zero_le _
    exact cost y

def mixingCost (n : ℕ) := 6*n*(n-1)

theorem Gap.quarter [Nonempty Q] (sc : TransitiveAction δ) (z : Gap f G ε) :
    Closer δ f G (mixingCost (Fintype.card Q)) (ε/4) := by
  rcases eq_or_lt_of_le z.budget with e|e
  · rw [← e,zero_div]
    exact (e.symm ▸ z : Gap f G 0).hold _ _
  obtain ⟨P,N,hp,hn,m,b₀,w⟩ := z
  have np : (0:ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  let γ := (ε/4) / Fintype.card Q
  have u : (Fintype.card Q:ℝ)*γ = ε/4 :=
    mul_div_cancel₀ _ np.ne'
  refine improve sc hp hn m w (by unfold γ; positivity) u.le ?_
  push_cast
  linarith only [u,b₀]

#print axioms Gap.quarter

end Cerny169
