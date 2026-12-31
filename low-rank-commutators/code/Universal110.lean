/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Restrict110

/-!
# A finite subcubic criterion without any component or alphabet hypotheses
-/

@[expose] public section

noncomputable section

namespace Cerny110

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable [Fintype Q] {r K : ℕ} {g : ℕ → ℕ}

def gate (g : ℕ → ℕ) (k : ℕ) := k * (cap (fun i ↦ g (k*i)) k + 1)

theorem Tests.all_ranks (pass : Tests δ g K) (pk : 0<k)
    (high : gate g k ≤ K) (enough : gate g k ≤ Fintype.card Q)
    (possible : ∃ v, (out δ v).card ≤ r) :
    ∃ w : List A, k*w.length ≤ Fintype.card Q ^ 3 ∧ (out δ w).card ≤ r := by
  obtain ⟨v,z⟩ := possible
  let n := Fintype.card Q
  have kn : k ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans enough
  have localCost (S : Finset Q) (cl : Closed δ S) (sc : Inside δ S) :
      RegionCost δ S k (n*n) v := by
    by_cases small : k*S.card ≤ n
    · exact small_price cl small v
    let c := cap (fun i ↦ g (k*i)) k
    have l : k*c ≤ gate g k := Nat.mul_le_mul_left k (Nat.le_succ _)
    have e : c ≤ S.card := Nat.le_of_mul_le_mul_left
      (l.trans (enough.trans (le_of_not_ge small))) pk
    have here := pass.transfer cl pk (le_of_not_ge small) (l.trans high)
    obtain ⟨w,t,b⟩ := here.rank (local_sc cl sc) pk le_rfl (by rwa [Fintype.card_coe])
      (r:=(out (localAction cl) v).card) ⟨v,le_rfl⟩
    rw [local_rank,local_rank] at b
    rw [Fintype.card_coe] at t
    have a : S.card ≤ n := card_le_univ _
    refine ⟨w,t.trans ?_,b⟩
    rw [pow_succ,sq,Nat.mul_comm (S.card*S.card)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul a a)
  obtain ⟨w,d,h⟩ := combine (Nat.mul_le_mul_right n kn) localCost (S:=univ)
    (fun _ ↦ subset_univ _)
  rw [card_univ] at d
  exact ⟨w,by rw [show Fintype.card Q ^ 3 = n*(n*n) by unfold n; ring]; exact d,
    h.trans z⟩

theorem expensive (g : ℕ → ℕ)
    (pk : 0 < k) (enough : gate g k ≤ Fintype.card Q)
    (possible : ∃ v, (out δ v).card ≤ r)
    (tooLong : ∀ w : List A, (out δ w).card ≤ r → Fintype.card Q ^ 3 < k*w.length) :
    ∃ i ≤ gate g k, 0 < i ∧ ∃ v : List A,
      g i * v.length ≤ Fintype.card Q * Fintype.card Q ∧
      (out δ v).card + Fintype.card Q / i < Fintype.card Q := by
  by_contra bad
  have pass : Tests δ g (gate g k) := fun i ip iu v l ↦
    le_of_not_gt fun z ↦ bad ⟨i,iu,ip,v,l,z⟩
  obtain ⟨w,c,z⟩ := pass.all_ranks pk le_rfl enough possible
  exact (not_lt.mpr c) (tooLong w z)

#print axioms Cerny110.Tests.all_ranks
#print axioms Cerny110.expensive

end Cerny110

