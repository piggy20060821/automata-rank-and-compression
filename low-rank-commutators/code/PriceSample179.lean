/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PriceFamily179
public import UniformShort177

/-!
# Simultaneous square-root accuracy up to a positive quadratic horizon
-/

@[expose] public section

noncomputable section

namespace Cerny179

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}

namespace Priced

variable {l m j : ℕ}

/-- One and the same physical terminal and one and the same row for every
length scale. The horizon coefficient c is independent of the order. -/
def Profile (l : ℕ) (B c : ℝ) (δ : A → Q → Q) (z : List A) : Prop :=
  ∃ (f : Q → ℝ) (v : List A) (ε : ℝ) (Y : Finset Q), 0 ≤ f ∧
    (1/(2*l:ℝ))*Fintype.card Q ≤ mass f ∧ mass f ≤ Fintype.card Q ∧
    0 < ε ∧ (Fintype.card Q:ℝ)^2*ε^2 < B ∧ Fintype.card Q ≤ 4*l*Y.card ∧
    ∀ y ∈ Y, y ∈ out δ v ∧ y ∉ out δ (z++v) ∧
      Accurate δ v y f (c*(Fintype.card Q:ℝ)^2) ε

theorem profile_at (lp : 1 ≤ l) (mp : 1 ≤ m)
    (ap : 0 < M) (tp : 0 < τ) (tl : τ ≤ 1) (pr : 8*τ*M < B)
    (fixed : 8*(l:ℝ)*(2+4*(m:ℝ)) ≤ M) (j1 : 256*(l:ℝ)*m ≤ τ*j)
    (np : 0 < Fintype.card Q)
    (guard : Hard δ (out δ p) ((m:ℝ)/(Fintype.card Q:ℝ)^2))
    (time : j*p.length ≤ (Fintype.card Q)^3)
    (gap : Fintype.card Q ≤ 2*l*((out δ p).card-(out δ z).card)) :
    Profile l B (τ/(8*M)) δ z := by
  let N := Fintype.card Q
  have rp : 0 < (N:ℝ) := Nat.cast_pos.mpr np
  have T2 : (j:ℝ)*p.length ≤ (N:ℝ)^3 := by exact_mod_cast time
  obtain ⟨ε,k,s,ep,small,et,kp,sl,floor,bill,last⟩ :=
    parameters rp tp ap fixed j1 T2 (Nat.cast_nonneg _)
  have mp' : 0 < (m:ℝ) := by exact_mod_cast mp
  have lp' : 0 < (l:ℝ) := by exact_mod_cast lp
  obtain ⟨f,g,w,nn,mf,_,_,size⟩ := all_costs guard rp tp sl (by positivity)
    ep small floor bill (one_div_pos.mpr (show 0 < (N:ℝ)^2 by positivity))
  let U := (out δ p).filter (Outlier δ (τ/(8*M)*(N:ℝ)^2) ε τ f g (w++p))
  have bad : 4*l*U.card ≤ N := by
    have h : 4*(l:ℝ)*U.card ≤ (N:ℝ) := by
      apply le_of_mul_le_mul_right _ kp
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ 4*(l:ℝ))).trans last
    exact_mod_cast h
  obtain ⟨Y,cy,prop⟩ := retained_costs w z p δ (τ/(8*M)*(N:ℝ)^2) ε τ f g tl gap bad
  have cap : N ≤ 2*l*(out δ p).card :=
    gap.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  refine ⟨f,w++p,ε,Y,nn,?_,by rw [mf]; exact_mod_cast (card_le_univ (out δ p)),ep,et.trans_lt pr,cy,prop⟩
  rw [mf,one_div,inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast cap

open Cerny177.Short

/-- Failure of uniform subcubic time forces square-root precision at all
actual costs simultaneously, starting with parameter B of our choice. -/
theorem profile_obstruction {C : ClassTest.{uQ,uA}} (bad : ¬ Uniform C) :
    ∃ l : ℕ, 1 ≤ l ∧ ∀ (B : ℝ), 0 < B → ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ),
      ∃ (Q : Type uQ) (A : Type uA) (_ : Fintype Q) (_ : DecidableEq Q)
        (_ : Nonempty Q) (δ : A → Q → Q) (z : List A),
        C Q A δ z ∧ TransitiveAction δ ∧ Slow δ l (out δ z).card ∧
        N ≤ Fintype.card Q ∧ Profile l B c δ z := by
  obtain ⟨l,m,lp,mp,ex⟩ := on_failure bad
  refine ⟨l,lp,?_⟩
  intro B bp
  have lp' : 1 ≤ (l:ℝ) := by exact_mod_cast lp
  have mp' : 0 < (m:ℝ) := by exact_mod_cast mp
  obtain ⟨M,τ,j,ap,tp,tl,pr,fixed,j1,_⟩ :=
    constants lp' mp' (show (0:ℝ) < 1/2 by norm_num) bp
  have fixed' : 8*(l:ℝ)*(2+4*(m:ℝ)) ≤ M := by linarith only [fixed]
  refine ⟨τ/(8*M),by positivity,?_⟩
  intro N
  by_contra fail
  apply ex (max j N)
  intro Q A i e nh δ z p ok sc slow big hard time gap
  obtain ⟨_,bn⟩ := max_le_iff.mp big
  have t := (Nat.mul_le_mul_right p.length (le_max_left j N)).trans time
  exact fail ⟨Q,A,i,e,nh,δ,z,ok,sc,slow,bn,
    profile_at lp mp ap tp tl pr fixed' j1 Fintype.card_pos hard t gap⟩

#print axioms profile_at
#print axioms profile_obstruction

end Priced

end Cerny179
