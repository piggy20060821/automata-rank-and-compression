/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Witness177
public import UniformShort177

/-!
# Cubic time forces simultaneous quiet readings to arbitrary precision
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

open Cerny177.Short Cerny110 Cerny124

universe uA
variable {C : ClassTest.{uQ,uA}} {H : ℕ} {T : ℝ}

/-- If uniform little-o time fails, there are arbitrarily large actions
admitting a sample even at arbitrarily small prescribed error constants. -/
theorem obstruction (bad : ¬ Uniform C) :
    ∃ l : ℕ, 1 ≤ l ∧ ∀ (H : ℕ) (B : ℝ) (_ : 1 ≤ H) (_ : 0 < B) (N : ℕ),
      ∃ (Q : Type uQ) (A : Type uA) (_ : Fintype Q) (_ : DecidableEq Q)
        (_ : Nonempty Q) (δ : A → Q → Q) (z : List A),
        C Q A δ z ∧ TransitiveAction δ ∧ Slow δ l (out δ z).card ∧
        N ≤ Fintype.card Q ∧ Sample l H B δ z := by
  obtain ⟨l,m,lp,mp,ex⟩ := on_failure bad
  refine ⟨l,lp,?_⟩
  intro H B hp bp N
  obtain ⟨j,fn⟩ := sample.{uQ,uA} lp mp hp bp
  by_contra fail
  apply ex (max j N)
  intro Q A i e nh δ z p ok sc slow big hard time gap
  obtain ⟨bj,bn⟩ := max_le_iff.mp big
  have t := (Nat.mul_le_mul_right p.length (le_max_left j N)).trans time
  exact fail ⟨Q,A,i,e,nh,δ,z,ok,sc,slow,bn,fn Fintype.card_pos bj hard t gap⟩

theorem uniform_detection (hp : 1 ≤ H) (tp : 0 < T)
    (detect : ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (δ : A → Q → Q) (z : List A), C Q A δ z → TransitiveAction δ → Detect H T δ z) :
    Uniform C := by
  by_contra fail
  obtain ⟨l,lp,fn⟩ := obstruction fail
  have lp' : 0 < (l:ℝ) := by exact_mod_cast lp
  let B := (1/(2*l:ℝ))^2/T
  have bp : 0 < B := by unfold B; positivity
  obtain ⟨Q,A,i,e,nh,δ,z,ok,sc,_,size,h⟩ := fn H B hp bp 1
  exact h.conflict size (detect δ z ok sc) tp (mul_div_cancel₀ _ tp.ne').le

def Observed (H : ℕ) : ClassTest.{uQ,uA} := fun _ _ _ _ δ z ↦ Observable H δ z

/-- Rank can be taken to be any target attained by the supplied z. -/
theorem observed_time (hp : 1 ≤ H) : Uniform (Observed.{uQ,uA} H) := by
  have hp' : 0 < (H:ℝ) := by exact_mod_cast hp
  exact uniform_detection hp (show (0:ℝ) < 32*H by positivity)
    (fun _ _ obs sc ↦ Observable.lower obs hp sc Fintype.card_pos)

theorem exposed_time {l : ℕ} (hp : 1 ≤ H) (lp : 1 ≤ l) :
    ∃ N : ℕ, ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      {δ : A → Q → Q} {w : List A} {b : A} {P : Finset ℕ} {i j : Q},
      Cerny125.Gate δ w b P i j → Links δ i j → TransitiveAction δ →
      2*(∑ d ∈ P,d) + 2*Fintype.card Q + w.length ≤ H*Fintype.card Q →
      N ≤ Fintype.card Q → ∀ z : List A,
        ∃ u, (out δ u).card ≤ (out δ z).card ∧ l*u.length < (Fintype.card Q)^3 := by
  obtain ⟨N,fn⟩ := observed_time.{uQ,uA} hp l lp
  refine ⟨N,?_⟩
  intro Q A _ _ _ δ w b P i j g edge sc limit big z
  exact fn δ z (connected g edge limit z) sc big

#print axioms obstruction
#print axioms uniform_detection
#print axioms exposed_time

end Quiet

end Cerny177
