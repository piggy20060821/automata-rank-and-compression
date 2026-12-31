/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Prepare188

/-!
# A subcubic bound when one reachable image implies the target
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110
open scoped Classical

open Cerny187.Exchange

open Cerny187.Low Cerny180.Thin

open Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open Cerny177 Cerny177.Quiet Cerny177.Short Cerny180.Bridge

open Cerny177.Waves Cerny179.Mark

namespace Join

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p r z : List A} {y : Q} {m n k H : ℕ} {t a b R : List A} {c d : A} {X Y S : Finset Q}
variable {F B : Finset Q} {E : List A → List A → Prop} {x : Q}
variable {P : Finset Q} {μ : Law A} {g : List A} {L : ℕ}

def PreparedCases (k H : ℕ) : ClassTest.{uQ,uA} :=
  fun Q A _ _ δ z ↦ ∃ g : List A, g.length ≤ 2*Fintype.card Q + H ∧
    Cover δ (Step δ k H) (out δ g) (out δ z)

theorem fast_prepared (k H : ℕ) : Uniform (PreparedCases.{uQ,uA} k H) := by
  apply uniform_short
  intro l m lp mp
  let C := lump l m 3 * (k+1)
  let J := 5*C + H + 2
  refine ⟨J,?_⟩
  intro Q A i d ne δ z p hc sc _ big guard cheap gap
  let n := Fintype.card Q
  have nn : 5*C + H + 2 ≤ n := big
  have np : 2 ≤ n := by omega
  have rate : C * (2*n+H+1) ≤ n^2 := by
    nlinarith only [Nat.mul_le_mul_right n (show 5*C ≤ n by omega),
      Nat.mul_le_mul_left C (show 2*n+H+1 ≤ 5*n by omega)]
  have le : 2*lump l m 3*(k+1) ≤ J := by
    rw [mul_assoc]
    change 2*C ≤ 5*C + H + 2
    omega
  obtain ⟨time,fee⟩ := real_fees (l:=l) (m:=m) (K:=3) (d:=k+1) (L:=2*n+H)
    np rate le cheap
  have gp : 0 < (m:ℝ)/(Fintype.card Q:ℝ)^2 := by
    have := Fintype.card_pos (α:=Q)
    positivity
  obtain ⟨g,lg,c⟩ := hc
  exact exclude lp (Nat.succ_pos _) (by decide : 1≤3) Fintype.card_pos gp guard gap
    time fee (prepared sc c lg le_rfl)


def Regions (k H : ℕ) : ClassTest.{uQ,uA} :=
  fun _ _ _ _ δ z ↦ ∀ (S : Finset _) (cl : Closed δ S), Inside δ S →
    ∃ w, (out (localAction cl) w).card ≤ (out (localAction cl) z).card ∧
      PreparedCases k H (↥S) _ (localAction cl) w

theorem everywhere (k H : ℕ) : Entire (Regions.{uQ,uA} k H) := by
  intro l _
  let s := l+1
  have ps : 0 < s := Nat.succ_pos _
  obtain ⟨M,b⟩ := fast_prepared.{uQ,uA} k H s ps
  refine ⟨s*(M+1),?_⟩
  intro Q A _ _ δ v ok big
  let n := Fintype.card Q
  have sn : s ≤ n := (Nat.le_mul_of_pos_right s (Nat.succ_pos _)).trans big
  have pn : 0 < n := ps.trans_le sn
  have cost (S : Finset Q) (cl : Closed δ S) (sc : Inside δ S) :
      RegionCost δ S s (n*n) v := by
    by_cases small : s*S.card ≤ n
    · exact small_price cl small v
    have m : M+1 ≤ S.card := Nat.le_of_mul_le_mul_left (big.trans (le_of_not_ge small)) ps
    have hh : Nonempty (↥S) := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨⟨x,hx⟩⟩
    obtain ⟨w,target,proof⟩ := ok S cl sc
    obtain ⟨u,hit,c⟩ := b (localAction cl) w proof (local_sc cl sc)
      (by rw [Fintype.card_coe];omega)
    have hh₁ := hit.trans target
    rw [local_rank,local_rank] at hh₁
    rw [Fintype.card_coe,pow_succ',sq] at c
    exact ⟨u,c.le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (card_le_univ _) (card_le_univ _))),hh₁⟩
  obtain ⟨u,c,hit⟩ := combine (Nat.mul_le_mul_right n sn) cost
    (S:=univ) (fun _ ↦ subset_univ _)
  rw [card_univ] at c
  refine ⟨u,hit,?_⟩
  change (l+1)*u.length ≤ n*(n*n) at c
  change l*u.length < n^3
  rw [pow_succ',sq]
  rcases Nat.eq_zero_or_pos u.length with h|h
  · rw [h,mul_zero]
    exact Nat.mul_pos pn (Nat.mul_pos pn pn)
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self l) h).trans_le c



#print axioms everywhere
end Join

end Cerny188
