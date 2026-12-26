/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Ever152

/-!
# For fixed defect and linear selection cost the physical price is subquadratic
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}

def batches (n L : ℕ) := n/L + 1

def bias (d L q : ℕ) :=
  (chunk q (steps d L L) * width d L L + (1+d) + 2)*L + 1

theorem enough_batches (n : ℕ) (p : 0 < L) : n ≤ batches n L * L := by
  rw [batches,mul_comm]
  exact (Nat.lt_mul_div_succ n p).le

theorem count_choices (n d L q : ℕ) (h : width d L L * L ≤ q) :
    (price n d L L q (batches n L) + batches n L)*L ≤ (d+3)*n + bias d L q := by
  have b : batches n L * L ≤ n+L := by
    rw [batches,Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have x : (n+1)/q * width d L L * L ≤ n+1 := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans (Nat.div_mul_le_self ..)
  unfold price charge bias
  have e := Nat.mul_le_mul_left (d+2) b
  linarith only [x,e]

def density (d s : ℕ) := 2*s*s*(d+4)+1

def layers (d L : ℕ) := width d L L*L+1

def threshold (d s : ℕ) :=
  let L := density d s
  max (bias d L (layers d L)) (2*s*(7+s))

theorem fee (b : threshold d s ≤ n) (cost : B ≤ s*n) (l : k ≤ B) :
    let L := density d s
    s * (bill n d L L (layers d L) (batches n L) (batches n L) B + k) ≤ n*n := by
  let L := density d s
  let q := layers d L
  let v := batches n L
  let P := price n d L L q v + v
  have big : bias d L q ≤ n := (max_le_iff.mp b).1
  have scale : 2*s*(7+s) ≤ n := (max_le_iff.mp b).2
  have x : P * L ≤ (d+4)*n := by
    have c : P * L ≤ (d+3)*n + bias d L q := count_choices n d L q (Nat.le_succ _)
    have r : (d+4)*n = (d+3)*n + n := Nat.succ_mul _ _
    omega
  have p : 2*s*(P*B) ≤ n*n := by
    calc
      _ ≤ 2*s*(P*(s*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cost)
      _ = 2*s*s*P*n := by ring
      _ ≤ n*n := by
        apply Nat.mul_le_mul_right
        apply Nat.le_of_mul_le_mul_left _ (show 0 < d+4 by omega)
        calc
          _ = P*(2*s*s*(d+4)) := by ring
          _ ≤ P*L := Nat.mul_le_mul_left _ (Nat.le_succ _)
          _ ≤ _ := x
  have r : 2*s*(7*n+k) ≤ n*n := by
    calc
      _ ≤ 2*s*(7*n+s*n) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (l.trans cost) _)
      _ = 2*s*(7+s)*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ scale
  change s * (P*B + 7*n + k) ≤ n*n
  linarith only [p,r]

#print axioms fee

end Cerny152
