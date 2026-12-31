/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Last177

/-!
# Extrapolation at a distance controlled by the number of visible periods
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

variable {I : Type*} [Fintype I] {c : I → ℕ → ℝ} {a : ℕ → ℝ} {d : ℕ}

def Tracks (P : Finset ℕ) (c : I → ℕ → ℝ) :=
  ∀ i, (∀ t, c i t = 0) ∨ ∃ d ∈ P, ∀ t, c i (d+t) = c i t

theorem repeat_mul (per : ∀ t, a (d+t) = a t) (k t : ℕ) : a (d*k+t) = a t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (d*k),Nat.add_assoc,per,ih]

omit [Fintype I] in
theorem Tracks.erase_period (h : Tracks (insert d P) c) (k : ℕ) :
    Tracks P (fun i t ↦ c i t - c i (d*k+t)) := by
  intro i
  rcases h i with flat | ⟨m,mem,same⟩
  · left
    intro t
    dsimp only
    rw [flat,flat,sub_zero]
  rcases mem_insert.mp mem with rfl | keep
  · left
    intro t
    dsimp only
    rw [repeat_mul same,sub_self]
  right
  exact ⟨m,keep,fun t ↦ by dsimp only; rw [same,Nat.add_left_comm _ m,same]⟩

/-- Every nonzero track repeats with a period in P. The interval on which
the centered sum is bounded starts at n, any initial transient may be ignored. -/
theorem Tracks.back (same : Tracks P c) (width : ∀ d ∈ P, 0 < d ∧ d ≤ n)
    (late : ∀ j, n ≤ j → j ≤ (2*P.card+1)*n → |(∑ i, c i j)-x| ≤ e) :
    |(∑ i, c i 0)-x| ≤ ((2:ℝ)^(P.card+1)-1)*e := by
  induction P using Finset.induction_on generalizing c e x with
  | empty =>
    have flat (i : I) (t : ℕ) : c i t = 0 := by
      rcases same i with h|⟨d,mem,_⟩
      · exact h t
      simp at mem
    have h := late n le_rfl (by simp)
    norm_num [flat] at h ⊢
    exact h
  | @insert d P out ih =>
    obtain ⟨pd,ld⟩ := width d (mem_insert_self ..)
    let k := n/d+1
    have limits : n ≤ d*k ∧ d*k ≤ 2*n := by
      unfold k
      rw [Nat.mul_succ]
      have h := Nat.mod_add_div n d
      have h' := Nat.mod_lt n pd
      omega
    rw [card_insert_of_notMem out] at late ⊢
    have span : (2*(P.card+1)+1)*n = (2*P.card+1)*n + 2*n := by ring
    have wave := ih (same.erase_period k)
      (fun m hm ↦ width m (mem_insert_of_mem hm)) (x:=0) (e:=2*e) (by
        intro j low high
        rw [sum_sub_distrib,sub_zero]
        have l := late j low (by omega)
        have r := late (d*k+j) (by omega) (by omega)
        have h := abs_sub_le (∑ i,c i j) x (∑ i,c i (d*k+j))
        rw [abs_sub_comm x] at h
        linarith only [h,l,r])
    rw [Nat.add_zero,sum_sub_distrib,sub_zero] at wave
    have l := late (d*k) limits.1 (by omega)
    have h := abs_sub_le (∑ i,c i 0) (∑ i,c i (d*k)) x
    rw [pow_succ (2:ℝ) (P.card+1)]
    linarith only [wave,l,h]

#print axioms Tracks.back

end Cerny179.Priced
