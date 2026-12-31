/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Boxes152

/-!
# A thin next layer inside every subset of times
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset

variable {T U V : Finset ℕ} {D : Finset ℤ} {a i j r t s m k n q : ℕ}

def probes (q k : ℕ) := 4 * (q+k+4)^2

def chunk (q k : ℕ) := (q * probes q k + 1)^k

theorem chunk_lt (q k : ℕ) : chunk q k < 2^probes q k := by
  let h := q+k+4
  have p : 4 ≤ h := by unfold h;omega
  have v : k < h := by unfold h;omega
  have l : q+1 ≤ h := by unfold h;omega
  have r : 1 ≤ probes q k := by
    change 1 ≤ 4*h^2
    nlinarith
  have b : probes q k ≤ h^3 := by
    change 4*h^2 ≤ h^3
    rw [pow_succ' h 2]
    exact Nat.mul_le_mul_right _ p
  have w : q*probes q k+1 ≤ h^4 := by
    calc
      _ ≤ (q+1)*probes q k := by rw [Nat.succ_mul];omega
      _ ≤ h*h^3 := Nat.mul_le_mul l b
      _ = _ := (pow_succ' h 3).symm
  have e : h*4*k < probes q k := by
    have o := Nat.mul_lt_mul_of_pos_left v (show 0 < h*4 by omega)
    change h*4*k < 4*h^2
    nlinarith
  have m : q*probes q k+1 ≤ (2^h)^4 :=
    w.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  refine (Nat.pow_le_pow_left m k).trans_lt ?_
  rw [← pow_mul,← pow_mul,← Nat.mul_assoc]
  exact Nat.pow_lt_pow_right (by omega) e

theorem double_blocks {f : ℕ → ℕ} (pq : 0 < q)
    (mono : Monotone f) (pos : 1 ≤ f 0)
    (h : ∀ i < q*n, f i + q*f i ≤ q*f (i+1)) : 2^n ≤ f (q*n) := by
  induction n with
  | zero => simpa using pos
  | succ n ih =>
    rw [Nat.mul_succ] at h ⊢
    have b : 2^n ≤ f (q*n) := ih (fun i c ↦ h i (by omega))
    have g (j : ℕ) (l : j ≤ q) :
        j*f (q*n) + q*f (q*n) ≤ q*f (q*n+j) := by
      induction j with
      | zero => simp
      | succ j ij =>
        have e := h (q*n+j) (by omega)
        have y := ij (by omega)
        have z : f (q*n) ≤ f (q*n+j) := mono (by omega)
        rw [Nat.succ_mul]
        rw [← Nat.add_assoc]
        omega
    apply Nat.le_of_mul_le_mul_left _ pq
    rw [pow_succ,mul_two,mul_add]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul_left _ b)).trans (g q le_rfl)

theorem thin_layer (pq : 0 < q) (aT : a ∈ T) (dk : D.card ≤ k) :
    ∃ r < q*probes q k, (box T a D (r+1) \ box T a D r).card * q ≤ (box T a D r).card := by
  by_contra! bad
  have g : 2^probes q k ≤ (box T a D (q*probes q k)).card := by
    apply double_blocks (f:=fun j ↦ (box T a D j).card) pq
    · exact fun _ _ h ↦ card_le_card (box_mono h)
    · exact card_pos.mpr ⟨a,box_center aT⟩
    intro i b
    have u := bad i b
    have e := card_sdiff_add_card_eq_card (show box T a D i ⊆ box T a D (i+1)
      from box_mono (Nat.le_succ _))
    have l := congrArg (fun n ↦ q*n) e
    simp only [Nat.mul_add] at l
    rw [mul_comm _ q] at u
    omega
  apply (Nat.not_le_of_gt (chunk_lt q k))
  exact (g.trans (box_size ..)).trans (Nat.pow_le_pow_right (Nat.succ_pos _) dk)

#print axioms thin_layer

end Cerny152
