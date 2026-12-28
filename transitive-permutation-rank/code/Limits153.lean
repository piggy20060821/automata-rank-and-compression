/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Presence153

/-!
# Explicit finite prices for the unrestricted transfer theorem
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}


def blockSize (s : ℕ) := 16*s*s
def samples (s K : ℕ) := 2*K*(8*s+1)*(K+1)*(K+1)
def slots (n s : ℕ) := n*n/(8*s)
def factorCost (m K : ℕ) := 1+(m+1)*((2*(m*K)+1)^K+1)
def cutoff (s : ℕ) :=
  let K := blockSize s
  let m := samples s K
  max (max K m) (8*s*factorCost m (K+1))

theorem round_up (n k : ℕ) : batches n k * k ≤ n+k := by
  rw [batches,Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem slot_count (hs : 0 < s) (n G : ℕ) :
    n*n*G ≤ (slots n s+1)*(8*s*G) := by
  rw [← mul_assoc,mul_comm (slots n s+1)]
  exact Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ _ (by positivity : 0 < 8*s)).le

theorem query_count (p : 0 < K) (big : samples s K ≤ n) :
    let e := batches n (samples s K)
    let G := e*(K+1)*(K+1)
    1+G+8*s*G ≤ batches n K := by
  let e := batches n (samples s K)
  let G := e*(K+1)*(K+1)
  have b : (G+8*s*G)*K ≤ n := by
    have l : e * samples s K ≤ n+samples s K := round_up ..
    have eq : e * samples s K = 2*((G+8*s*G)*K) := by
      unfold samples G
      ring
    omega
  have u := (Nat.le_div_iff_mul_le p).mpr b
  change 1+G+8*s*G ≤ n/K+1
  omega

theorem observation_time (p : 0 < n) (h : 0 < s)
    (b : 8*s*factorCost m K ≤ n) :
    n-1 + expense n m K + (slots n s+1) ≤ 2*(slots n s+1) := by
  have b₁ : n-1 + expense n m K ≤ factorCost m K*n := by
    let A := (2*(m*K)+1)^K
    have t := Nat.mul_le_mul_left (m+1) (show n*A+1 ≤ n*A+n by omega)
    change n-1 + (m+1)*(n*A+1) ≤ (1+(m+1)*(A+1))*n
    linarith only [t,Nat.sub_le n 1]
  have b₂ : factorCost m K*n ≤ slots n s := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 8*s)).mpr
    rw [mul_comm _ (8*s),← mul_assoc]
    exact Nat.mul_le_mul_right _ b
  omega

theorem charge_time (h : 0 < s) (big : blockSize s ≤ n)
    (len : l ≤ s*n) :
    let q := batches n (blockSize s)
    (q+(q+2))*(s*n) + 2*(slots n s+1) + l ≤ n*n/s := by
  let K := blockSize s
  let q := batches n K
  have a : q * (16*s*s) ≤ n + 16*s*s := round_up ..
  have u : 2*s*(q+(q+2)+1)*s ≤ n := by
    unfold blockSize at big
    linarith only [a,big]
  have r : 2*s*((q+(q+2))*(s*n)+l) ≤ n*n := by
    linarith only [Nat.mul_le_mul_right n u,Nat.mul_le_mul_left (2*s) len]
  have v : 8*s ≤ n*n := by
    have g : 8*s ≤ n := by
      unfold blockSize at big
      nlinarith only [big, Nat.mul_le_mul_left s (show 1 ≤ s by omega), Nat.zero_le s]
    exact g.trans (Nat.le_mul_of_pos_right n (by omega))
  have y : 2*s*(2*(slots n s+1)) ≤ n*n := by
    have t : slots n s*(8*s) ≤ n*n := Nat.div_mul_le_self ..
    linarith only [t,v]
  apply (Nat.le_div_iff_mul_le h).mpr
  change ((q+(q+2))*(s*n) + 2*(slots n s+1) + l)*s ≤ n*n
  linarith only [r,y]

#print axioms charge_time

end Cerny153
