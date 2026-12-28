/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectBudget155

/-!
# A positive quadratic interval at explicit scale

At each fixed scale s the interval still has positive quadratic length and its
protected set has positive linear size. The tests apply to every finite alphabet.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104

variable {n q s : ℕ}

def depth (n s : ℕ) := n^2 / (4*(7*s)^4)

private theorem numeric (pos : 0 < q) (n : ℕ) :
    Scale n (n/2) (2*(n/q+1)) (n/q+1) q (q-1) q (q*q) (4*q^3) (n/(4*q)) := by
  have h := Nat.lt_mul_div_succ n pos
  have a : q - (q-1) = 1 := by omega
  constructor
  · exact Nat.mul_pos (by decide) (Nat.succ_pos _)
  · rw [Nat.mul_comm (n/q+1),Nat.add_mul,one_mul]
    omega
  · omega
  · rw [a,one_mul]
    omega
  · have t := Nat.lt_mul_div_succ n (show 0 < 4*q by omega)
    convert Nat.mul_lt_mul_of_pos_right t (Nat.mul_pos pos pos) using 1
    ring
  · have t := Nat.mul_div_le n (4*q)
    have b := Nat.mul_le_mul_right (n/(4*q)) (Nat.sub_le q 1)
    rw [a,one_mul,Nat.mul_left_comm q 2]
    rw [Nat.mul_assoc] at t
    omega

private theorem cost (pos : 0 < s) (big : 7*s ≤ n) :
    4*(7*s)^3*depth n s + ((n/(7*s)+1)+2*(n/(7*s)+1))*(n-1) ≤ n^2/s := by
  let q := 7*s
  have m : 0 < q := by unfold q;omega
  have k : q ≤ n := big
  have t := Nat.mul_div_le (n^2) (4*q^4)
  have d : q*(n/q+1) ≤ 2*n := by
    rw [Nat.mul_add,Nat.mul_one]
    have h := Nat.mul_div_le n q
    omega
  have b := Nat.mul_le_mul d (Nat.sub_le n 1)
  apply (Nat.le_div_iff_mul_le pos).mpr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 7 by decide)
  change 7*((4*q^3*(n^2/(4*q^4)) + ((n/q+1)+2*(n/q+1))*(n-1))*s) ≤ 7*n^2
  calc
    _ = (4*q^4)*(n^2/(4*q^4)) + 3*(q*(n/q+1)*(n-1)) := by unfold q;ring
    _ ≤ n^2 + 3*(2*n*n) := Nat.add_le_add t (Nat.mul_le_mul_left 3 b)
    _ = 7*n^2 := by ring

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {r : Q → ℕ} {X : Finset Q}

/-- A long-lived, sufficiently heavy row forces a large fixed window.
The graph operations in the conclusion are for the original, unmodified action. -/
theorem long_window (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ w : List A, ∀ x y, run δ w x = run δ w y)
    (pos : 0 < s) (big : 7*s ≤ Fintype.card Q)
    (safe : Safe δ (Fintype.card Q ^ 2 / s) r) (large : Fintype.card Q ≤ total r) :
    ∃ L S, Fintype.card Q / 2 ≤ (7*s-1)*S.card ∧ Window δ S L (depth (Fintype.card Q) s) :=
  obstruction sc reset (by omega) (numeric (by omega : 0 < 7*s) _)
    (safe.down (cost pos big)) large

/-- If no such interval exists, every fixed half-size subset can be compressed
within the displayed price. -/
theorem half_price (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ w : List A, ∀ x y, run δ w x = run δ w y)
    (pos : 0 < s) (big : 7*s ≤ Fintype.card Q)
    (no : ¬∃ L S, Fintype.card Q / 2 ≤ (7*s-1)*S.card ∧
      Window δ S L (depth (Fintype.card Q) s))
    (large : Fintype.card Q ≤ 2*X.card) :
    ∃ v : List A, v.length ≤ Fintype.card Q ^ 2 / s ∧
      ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ run δ v x = run δ v y := by
  obtain ⟨v,b,e⟩ := half sc reset (by omega) (numeric (by omega : 0 < 7*s) _) large no
  exact ⟨v,b.trans (cost pos big),e⟩

#print axioms long_window
#print axioms half_price

end Cerny155.Redirect
