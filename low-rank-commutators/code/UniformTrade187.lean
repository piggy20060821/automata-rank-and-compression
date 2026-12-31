/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Chains187
public import LocalUniform177
public import Crossing180

/-!
# A uniform subcubic rank bound from short relators of bounded rank
-/

@[expose] public section

noncomputable section

namespace Cerny187

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet Cerny179.Mark
open scoped Classical

open Cerny177.Waves Cerny180.Thin

open Exchange Slide

open Cerny177.Short Cerny180.Bridge

namespace Low

universe uQ uA uI
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p r z : List A} {P Y X D : Finset Q} {L h m H : ℕ} {x y i : Q}
    {μ : Law A} {β κ ξ ε τ : ℝ} {I : Type uI}
variable {R a b t : List A} {U : Q → Fin m → ℝ}
variable {k : ℕ}

def Class (k H : ℕ) : ClassTest.{uQ,uA} :=
  fun _ _ _ _ δ _ ↦ Trades δ k H

theorem connected (k H : ℕ) : Uniform (Class.{uQ,uA} k H) := by
  apply uniform_short
  intro l m lp mp
  let C := lump l m 2 * (k+1)
  let J := 5*C + H + 2
  refine ⟨J,?_⟩
  intro Q A i d ne δ z p hc sc _ big guard cheap gap
  let n := Fintype.card Q
  have nn : 5*C + H + 2 ≤ n := big
  have np : 2 ≤ n := by omega
  have rate : C * (3*n+H+1) ≤ n^2 := by
    nlinarith only [Nat.mul_le_mul_right n (show 5*C ≤ n by omega),
      Nat.mul_le_mul_left C (show 3*n+H+1 ≤ 5*n by omega)]
  have le : 2*lump l m 2*(k+1) ≤ J := by
    rw [mul_assoc]
    change 2*C ≤ 5*C + H + 2
    omega
  obtain ⟨time,fee⟩ := real_fees (l:=l) (m:=m) (K:=2) (d:=k+1) (L:=3*n+H)
    np rate le cheap
  have gp : 0 < (m:ℝ)/(Fintype.card Q:ℝ)^2 := by
    have := Fintype.card_pos (α:=Q)
    positivity
  exact exclude lp (Nat.succ_pos _) (by decide : 1≤2) Fintype.card_pos gp guard gap
    time fee (attack z sc hc)

/-- All finite actions satisfying the rewrite hypothesis. The bound is uniform
over alphabets and over all comparison words, including words of minimum rank. -/
theorem entire (k H : ℕ) : Entire (Class.{uQ,uA} k H) := by
  apply all_components (connected k H)
  intro Q A i j δ z tr S cl
  exact restrictTrades cl tr

def Commutators (k : ℕ) : ClassTest.{uQ,uA} :=
  fun _ A _ _ δ _ ↦ ∀ c a : A, Small δ [c,a] [a,c] k

theorem commutators (k : ℕ) : Entire (Commutators.{uQ,uA} k) := by
  intro l lp
  obtain ⟨N,ok⟩ := entire.{uQ,uA} k 2 l lp
  refine ⟨N,?_⟩
  intro Q A i j δ z comm big
  apply ok δ z _ big
  intro c a
  exact ⟨a, Relation.EqvGen.rel _ _ ⟨by simp,comm c a⟩⟩

#print axioms entire
#print axioms commutators

end Low

end Cerny187
