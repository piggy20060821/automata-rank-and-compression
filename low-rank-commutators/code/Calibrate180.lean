/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MenuBill180

/-!
# Choose finite prices before the state set and the alphabet
-/

@[expose] public section

noncomputable section

namespace Cerny180

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}
open Cerny177.Waves Cerny177.Short
namespace Bridge
variable {i j k l h m H J K L N D₀ : ℕ} {R r : List A}

/-- The tuning parameter J is fixed before the order of the action is known. -/
theorem tuning (l m k : ℕ) (lp : 1 ≤ l) (mp : 1 ≤ m) :
    ∃ J : ℕ, ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (δ : A → Q → Q) (z p : List A), Bounded δ z k → J ≤ Fintype.card Q →
      J*p.length ≤ (Fintype.card Q)^3 →
      ∃ (R : List A) (h : ℕ), (∀ b ∈ z, ∀ r : List A, r.length ≤ Fintype.card Q →
        ((out δ (R++r)).filter fun x ↦ x ∉ Function.periodicPts (δ b)).card ≤ h) ∧
      let K : ℕ := 2^(k+1)+1
      let L := R.length+(2*k+3)*Fintype.card Q
      let γ := (m:ℝ)/(Fintype.card Q:ℝ)^2
      1024*(l:ℝ)^2*(↑(h+1):ℝ)*K*γ*(p.length+L+1) ≤ Fintype.card Q ∧
      1024*(l:ℝ)^2*(↑(h+1):ℝ)*(K:ℝ)^2*γ*(L+1) ≤ 1 := by
  let K : ℕ := 2^(k+1)+1
  let C := lump l m K
  let D := 4*C*(k+3)
  let J := 2 + 2*C*(k+3)*2^D*(2*k+4)
  have dp : 0 < D := by unfold D C K lump;positivity
  refine ⟨J,?_⟩
  intro Q A _ _ _ δ z p ok big pay
  obtain ⟨i,R,pi,li,t,c⟩ := common_frame Fintype.card_pos ok dp
  refine ⟨R,k+2*i,c,?_⟩
  have np : 2 ≤ Fintype.card Q := le_trans (by unfold J;omega) big
  have bill := route_pay pi li (show D = 4*C*(k+3) from rfl) t
    (le_trans (by unfold J;omega) big) Fintype.card_pos
  have use : 2*C*(k+2*i+1) ≤ J := by
    have a := Nat.mul_le_mul_left (2*C) ((factor pi k).trans (Nat.mul_le_mul_left _ li))
    have b := Nat.le_mul_of_pos_right (2*C*(k+3)*2^D) (show 0 < 2*k+4 by omega)
    unfold J
    nlinarith only [a,b]
  exact real_fees np bill use pay

#print axioms tuning

end Bridge

end Cerny180
