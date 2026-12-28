/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ShortCost177

/-!
# Pigeonholes inside and across cubic budget windows
-/

@[expose] public section

noncomputable section

namespace Cerny177.Short

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny173.Scale Cerny176.Traces
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w : List A} {c x b E : ℝ} {a i j k d h m n r K L U V W T B : ℕ}

/-- Regardless of how separated the rank jumps are, some fixed denominator
has a narrow band reaching arbitrarily small budgets on arbitrarily late inputs.
No convergence of the ranks is necessary here. -/
theorem common_band {N : ℕ → ℕ} {R : ℕ → ℕ → ℕ}
    (pos : ∀ i, 0 < N i) (cap : ∀ i k, R i k ≤ N i) (a k : ℕ) :
    ∃ K ≥ a, ∀ h ≥ a, ∀ t : ℕ, ∃ i ≥ t, k*(R i h - R i K) ≤ N i := by
  by_contra! bad
  have many (j : ℕ) : ∃ K ≥ a, ∃ t, ∀ i ≥ t, j*N i ≤ k*R i K := by
    induction j with
    | zero => exact ⟨a,le_rfl,0,fun i _ ↦ by simp⟩
    | succ j ih =>
      obtain ⟨K,ak,t,low⟩ := ih
      obtain ⟨h,ah,u,next⟩ := bad K ak
      refine ⟨h,ah,max t u,fun i hi ↦ ?_⟩
      have first := low i ((le_max_left ..).trans hi)
      have more := next i ((le_max_right ..).trans hi)
      rw [Nat.mul_sub] at more
      rw [Nat.succ_mul]
      omega
  obtain ⟨K,_,t,large⟩ := many (k+1)
  have hit := large t le_rfl
  rw [Nat.succ_mul] at hit
  have bound := Nat.mul_le_mul_left k (cap t K)
  have pn := pos t
  omega

/-- Among k consecutive short doublings, some step loses at most n/k
states, with explicit control of the clock. -/
theorem small_doubling {f : ℕ → ℕ} (cap : f a ≤ n)
    (low : n^2 ≤ a) (pk : 0 < k) :
    ∃ U, a ≤ U ∧ U ≤ 4^k*a ∧ k*(f U - f (2*U+2*n^2)) ≤ n := by
  by_contra! bad
  have rise (i : ℕ) (ik : i ≤ k) :
      ∃ U, a ≤ U ∧ U ≤ 4^i*a ∧ i*(n+1) + k*f U ≤ k*f a := by
    induction i with
    | zero => exact ⟨a,le_rfl,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨U,au,u,price⟩ := ih (by omega)
      have now := bad U au (u.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (by decide : (0:ℕ)<4) (show i≤k by omega))))
      refine ⟨2*U+2*n^2,by omega,?_,?_⟩
      · rw [pow_succ' (4:ℕ) i,Nat.mul_assoc]
        omega
      · rw [Nat.succ_mul]
        rw [Nat.mul_sub] at now
        omega
  obtain ⟨_,_,_,endcost⟩ := rise k le_rfl
  rw [Nat.mul_succ] at endcost
  have less := Nat.mul_le_mul_left k cap
  omega

#print axioms common_band
#print axioms small_doubling

end Cerny177.Short
