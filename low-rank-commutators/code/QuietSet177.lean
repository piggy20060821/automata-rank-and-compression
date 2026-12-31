/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WindowCost177
public import Survivors177

/-!
# A common quiet family at any prescribed linear discount scale
-/

@[expose] public section

noncomputable section

namespace Cerny177

open Finset Cerny104 Cerny105 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D : ℝ} {f g : Q → ℝ}

namespace Quiet

open Cerny177.Waves

universe uA

/-- The witnessing word z may have arbitrary cost. Both the terminal v
and the nonnegative input f are fixed for every column and every prefix. -/
def Sample (l H : ℕ) (B : ℝ) (δ : A → Q → Q) (z : List A) : Prop :=
  ∃ (f : Q → ℝ) (v : List A) (ε : ℝ) (Y : Finset Q), 0 ≤ f ∧
    (1/(2*l:ℝ))*Fintype.card Q ≤ mass f ∧
    0 < ε ∧ (Fintype.card Q:ℝ)*ε^2 < B ∧ Fintype.card Q ≤ 4*l*Y.card ∧
    ∀ y ∈ Y, y ∈ out δ v ∧ y ∉ out δ (z++v) ∧
      Silent δ v y f (act δ v f y) (1-1/(2*H*Fintype.card Q:ℝ)) ε

variable {l m H j : ℕ} {T : ℝ}

theorem sample_at (lp : 1 ≤ l) (mp : 1 ≤ m) (hp : 1 ≤ H)
    (ap : 0 < T) (tp : 0 < τ) (tl : τ ≤ 1) (pr : 8*τ*T < B)
    (fixed : 8*(l:ℝ)*(2+8*(m:ℝ)*H) ≤ T)
    (j1 : 256*(l:ℝ)*m ≤ τ*j) (tj : 8*T ≤ τ*j)
    (np : 0 < Fintype.card Q) (nj : j ≤ Fintype.card Q)
    (guard : Hard δ (out δ p) ((m:ℝ)/(Fintype.card Q:ℝ)^2))
    (time : j*p.length ≤ (Fintype.card Q)^3)
    (gap : Fintype.card Q ≤ 2*l*((out δ p).card-(out δ z).card)) :
    Sample l H B δ z := by
  let N := Fintype.card Q
  have rp : 0 < (N:ℝ) := Nat.cast_pos.mpr np
  have T1 := tj.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr nj) tp.le)
  have T2 : (j:ℝ)*p.length ≤ (N:ℝ)^3 := by exact_mod_cast time
  obtain ⟨ε,k,s,ep,small,et,kp,sl,floor,bill,last⟩ :=
    numbers rp tp ap fixed j1 T2 (Nat.cast_nonneg _) T1
  obtain ⟨rl,ru⟩ := good_discount np hp
  have mp' : 0 < (m:ℝ) := by exact_mod_cast mp
  have hp' : 0 < (H:ℝ) := by exact_mod_cast hp
  have lp' : 0 < (l:ℝ) := by exact_mod_cast lp
  have cost : 1 ≤ 2*(H:ℝ)*N * (1-(1-1/(2*(H:ℝ)*N))) := by
    rw [sub_sub_cancel,mul_one_div_cancel (by positivity : 2*(H:ℝ)*N ≠ 0)]
  obtain ⟨f,g,w,nn,mf,_,_,size⟩ := weighted guard rp tp sl (by positivity)
    rl.le ru.le cost (by positivity) ep small floor bill (one_div_pos.mpr rp)
  let U := (out δ p).filter (Bad δ (1-1/(2*H*N:ℝ)) ε τ f g (w++p))
  have bad : 4*l*U.card ≤ N := by
    have h : 4*(l:ℝ)*U.card ≤ (N:ℝ) := by
      apply le_of_mul_le_mul_right _ kp
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ 4*(l:ℝ))).trans last
    exact_mod_cast h
  obtain ⟨Y,cy,prop⟩ := retained w z p δ (1-1/(2*H*N:ℝ)) ε τ f g tl gap bad
  have cap : N ≤ 2*l*(out δ p).card :=
    gap.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  refine ⟨f,w++p,ε,Y,nn,?_,ep,et.trans_lt pr,cy,prop⟩
  rw [mf,one_div,inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast cap

theorem sample {B : ℝ} (lp : 1 ≤ l) (mp : 1 ≤ m) (hp : 1 ≤ H)
    (pr : 0 < B) :
    ∃ j : ℕ, ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
      {δ : A → Q → Q} {p z : List A}, 0 < Fintype.card Q → j ≤ Fintype.card Q →
      Hard δ (out δ p) ((m:ℝ)/(Fintype.card Q:ℝ)^2) →
      j*p.length ≤ (Fintype.card Q)^3 →
      Fintype.card Q ≤ 2*l*((out δ p).card-(out δ z).card) → Sample l H B δ z := by
  obtain ⟨T,τ,j,ap,tp,tl,h,fixed,j1,tj⟩ := constants
    (a:=(l:ℝ)) (L:=(m:ℝ)) (H:=(H:ℝ))
    (by exact_mod_cast lp) (by exact_mod_cast mp) (by exact_mod_cast hp) pr
  refine ⟨j,?_⟩
  intro Q A i e δ p z
  exact sample_at lp mp hp ap tp tl h fixed j1 tj

#print axioms sample

end Quiet

end Cerny177
