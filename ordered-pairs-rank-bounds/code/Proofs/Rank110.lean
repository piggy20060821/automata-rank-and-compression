/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Finite110

/-!
# Finite rank conclusion for every attainable target, including the reset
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

variable {M n a₀ C₀ d L : ℕ}

theorem pay_small {r : ℕ} (fast : 2*k*t ≤ n*n) :
    k * payment t (n*(n-1)/2) (n/k) r n ≤ n^3 := by
  let x := n-max r (n/k)
  let y := min n (n/k)-r
  have small : k*y ≤ n :=
    (Nat.mul_le_mul_left k ((Nat.sub_le (min n (n/k)) r).trans (min_le_right ..))).trans (Nat.mul_div_le ..)
  have slow : 2 * (n * (n-1) / 2) ≤ n*n :=
    (Nat.mul_div_le ..).trans (Nat.mul_le_mul_left n (by omega))
  have short : 2*k*(x*t) ≤ n^3 := by
    calc
      2*k*(x*t) = x*(2*k*t) := by ring
      _ ≤ n*(n*n) := Nat.mul_le_mul (Nat.sub_le ..) fast
      _ = _ := by ring
  have endgame : 2*k*(y*(n*(n-1)/2)) ≤ n^3 := by
    calc
      2*k*(y*(n*(n-1)/2)) = k*y*(2*(n*(n-1)/2)) := by ring
      _ ≤ n*(n*n) := Nat.mul_le_mul small slow
      _ = _ := by ring
  change k * (x*t+y*(n*(n-1)/2)) ≤ _
  rw [Nat.mul_add]
  rw [Nat.mul_assoc 2 k] at short endgame
  omega

variable [Fintype Q] {g : ℕ → ℕ} {r K : ℕ}

def cap (g : ℕ → ℕ) (k : ℕ) := threshold g (2*k) (2*k) (2*k)

theorem Tests.rank (pass : Tests δ g K) (sc : TransitiveAction δ) (pk : 0 < k)
    (above : cap g k ≤ K) (enough : cap g k ≤ Fintype.card Q)
    (possible : ∃ v, (out δ v).card ≤ r) :
    ∃ w : List A, k * w.length ≤ (Fintype.card Q)^3 ∧ (out δ w).card ≤ r := by
  let n := Fintype.card Q
  let b := 2*k
  have pb : 0 < b := Nat.mul_pos (by decide) pk
  obtain ⟨t,small,plan⟩ := pass.plan (a₀:=b) (i:=b) (b:=b) pb above enough
  have cut : (b+b)*n < (b+1)*(b*(n/k+1)) := by
    rw [Nat.mul_left_comm (b+1) b,← Nat.two_mul,Nat.mul_comm 2 b,Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ pb
    have l := Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ n pk) (by decide : 0 < 2)
    rw [← Nat.mul_assoc] at l
    exact l.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _))
  obtain ⟨w,c,z⟩ := plan.whole sc possible cut
  exact ⟨w,(Nat.mul_le_mul_left k c).trans (pay_small small),z⟩

theorem force_loss (sc : TransitiveAction δ) (g : ℕ → ℕ)
    (pk : 0 < k) (enough : cap g k ≤ Fintype.card Q)
    (possible : ∃ v, (out δ v).card ≤ r)
    (tooLong : ∀ w : List A, (out δ w).card ≤ r → Fintype.card Q ^ 3 < k*w.length) :
    ∃ i ≤ cap g k, 0 < i ∧ ∃ v : List A,
      g i * v.length ≤ Fintype.card Q * Fintype.card Q ∧
      (out δ v).card + Fintype.card Q / i < Fintype.card Q := by
  by_contra bad
  have pass : Tests δ g (cap g k) := fun i ip iu v l ↦
    le_of_not_gt fun z ↦ bad ⟨i,iu,ip,v,l,z⟩
  obtain ⟨w,c,z⟩ := pass.rank sc pk le_rfl enough possible
  exact (not_lt.mpr c) (tooLong w z)

#print axioms Cerny110.Tests.rank
#print axioms Cerny110.force_loss

end Cerny110
