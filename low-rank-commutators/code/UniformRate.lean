/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Trading188

/-!
# A uniform finite threshold, with no upper bound on the state count

We choose the largest affordable exponent. The graph bound and its
commutator specialization concern a single actual word of minimum rank.
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open Cerny173.Scale Cerny174.Events Cerny177.Short Cerny180.Thin
open scoped Classical
open Cerny177 Cerny177.Quiet Cerny187.Low Cerny188.Join Cerny180.Bridge Cerny176.Design

namespace Rates

variable {e d n H : ℕ}

theorem next_exponent (he : 21 ≤ e) : 2601 * (e + 1)^2 ≤ 2^e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    rw [pow_succ]
    have sq : (e + 1 + 1)^2 ≤ 2 * (e + 1)^2 := by nlinarith
    exact (Nat.mul_le_mul_left 2601 sq).trans (by omega)

theorem small_exp (he : 21 ≤ e) (size : 2^(2601 * e^2) ≤ n) :
    2^e ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 2601 * e^2 by nlinarith)).trans size

theorem select_exponent (hd : 21 ≤ d) (size : 2^(2601 * d^2) ≤ n) :
    ∃ e : ℕ, d ≤ e ∧ 2^(2601 * e^2) ≤ n ∧ n ≤ 2^(2^e:ℕ) := by
  let F := fun j : ℕ ↦ 2^(2601 * j^2) ≤ n
  let e := Nat.findGreatest F n
  have dn : d < n := Nat.lt_two_pow_self.trans_le (small_exp hd size)
  have de : d ≤ e := Nat.le_findGreatest (P:=F) dn.le size
  have ee : F e := Nat.findGreatest_spec (P:=F) dn.le size
  have ep := hd.trans de
  have en : e < n := Nat.lt_two_pow_self.trans_le (small_exp ep ee)
  have bad : ¬F (e+1) := Nat.findGreatest_is_greatest (P:=F) (Nat.lt_succ_self e) en
  exact ⟨e, de, ee, (le_of_not_ge bad).trans
    (Nat.pow_le_pow_right (by decide) (next_exponent ep))⟩

theorem sufficient_space (he : 21 ≤ e) (size : 2^(2601 * e^2) ≤ n) (hh : H ≤ n) :
    (2^e)^2 * (2^(2500*e^2) * (n+(2*n+H)+1)) ≤ n^2 := by
  have pos : 0 < n := lt_of_lt_of_le (by positivity) size
  have scale : e*2 + 2500*e^2 + 3 ≤ 2601*e^2 := by nlinarith
  calc
    _ ≤ (2^e)^2 * (2^(2500*e^2) * (2^3 * n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by norm_num; omega))
    _ = 2^(e*2 + 2500*e^2 + 3) * n := by
      rw [pow_add, pow_add, pow_mul 2 e 2]
      ac_rfl
    _ ≤ n*n := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) scale).trans size)
    _ = n^2 := by rw [sq]

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {k : ℕ}

/-- Uniform finite bound for chains, allowing words up to the state count. -/
theorem graph_bound (nq : n = Fintype.card Q)
    (tr : Trades δ k H) (hh : H ≤ n) (hd : 21 ≤ d)
    (size : 2^(2601*d^2) ≤ n) (dim : k+1 ≤ 2^d) (z : List A) :
    ∃ u : List A, (out δ u).card ≤ (out δ z).card ∧ 2^d*u.length ≤ n^3 := by
  obtain ⟨e, de, affordable, upper⟩ := select_exponent hd size
  have ep := hd.trans de
  have grow := Nat.pow_le_pow_right (by decide : 0 < 2) de
  have conditions : Regions k H Q A δ z := local_trades tr
  obtain ⟨u, hit, fee⟩ := regional nq conditions (by omega : 20 ≤ e)
    (small_exp ep affordable) upper (dim.trans grow) (sufficient_space ep affordable hh)
  exact ⟨u, hit, (Nat.mul_le_mul_right u.length grow).trans fee⟩

/-- A word of minimum rank, with the same cost even when the target is unspecified. -/
theorem graph_minimum (nq : n = Fintype.card Q)
    (tr : Trades δ k H) (hh : H ≤ n) (hd : 21 ≤ d)
    (size : 2^(2601*d^2) ≤ n) (dim : k+1 ≤ 2^d) :
    ∃ u : List A, (∀ v : List A, (out δ u).card ≤ (out δ v).card) ∧ 2^d*u.length ≤ n^3 := by
  classical
  have any : ∃ r : ℕ, ∃ w : List A, (out δ w).card = r := ⟨_, [], rfl⟩
  obtain ⟨z,hz⟩ := Nat.find_spec any
  obtain ⟨u, hit, fee⟩ := graph_bound nq tr hh hd size dim z
  refine ⟨u, fun v ↦ hit.trans ?_, fee⟩
  rw [hz]
  exact Nat.find_min' any ⟨v, rfl⟩

/-- A direct matrix hypothesis, with no strong connectivity or alphabet-size bound. -/
theorem commutator_minimum (nq : n = Fintype.card Q)
    (br : ∀ a b : A, Module.finrank ℝ (LinearMap.range
      ((Cerny187.Low.pull δ [a]).comp (Cerny187.Low.pull δ [b]) - (Cerny187.Low.pull δ [b]).comp (Cerny187.Low.pull δ [a]))) ≤ k)
    (hd : 21 ≤ d) (size : 2^(2601*d^2) ≤ n) (dim : k+1 ≤ 2^d) :
    ∃ u : List A, (∀ v : List A, (out δ u).card ≤ (out δ v).card) ∧ 2^d*u.length ≤ n^3 := by
  have hh : 2 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ d by omega)).trans (small_exp hd size)
  apply graph_minimum nq _ hh hd size dim
  intro a b
  refine ⟨b,.rel _ _ ⟨by simp,by_rank.mpr ?_⟩⟩
  have h := br a b
  rw [← Cerny187.Low.cat,← Cerny187.Low.cat] at h
  exact h

#print axioms graph_bound
#print axioms graph_minimum
#print axioms commutator_minimum

end Rates

end Cerny188
