/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Basins180

/-!
# All costs for the selected image and its two short tests
-/

@[expose] public section

noncomputable section

namespace Cerny180

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}
open Cerny177.Waves Cerny177.Short
namespace Bridge
variable {i j k l h m H J K L N D₀ : ℕ} {R r : List A}

variable {s t C d M₀ F : ℕ}

theorem factor (i1 : 1 ≤ i) (k : ℕ) : k+2*i+1 ≤ (k+3)*i := by
  nlinarith only [Nat.mul_le_mul_left k i1,i1]

theorem route_pay (i1 : 1 ≤ i) (i2 : i ≤ 2^D₀)
    (scale : D₀ = 4*C*(k+3))
    (cheap : D₀*i*t ≤ 2*N^2)
    (big : 2*C*(k+3)*2^D₀*(2*k+4) ≤ N)
    (p : 0 < N) :
    C*(k+2*i+1)*(t+(2*k+3)*N+1) ≤ N^2 := by
  have f := factor i1 k
  have a : 2*C*(k+2*i+1)*t ≤ N^2 := by
    rw [scale] at cheap
    nlinarith only [cheap,Nat.mul_le_mul_left (4*C*t) f]
  have le : (2*k+3)*N+1 ≤ (2*k+4)*N := by nlinarith only [p]
  have b : 2*C*(k+2*i+1)*((2*k+3)*N+1) ≤ N^2 := by
    have b1 := Nat.mul_le_mul (Nat.mul_le_mul_left (2*C)
      (f.trans (Nat.mul_le_mul_left _ i2))) le
    nlinarith only [b1,Nat.mul_le_mul_right N big]
  nlinarith only [a,b]

theorem both_pay (np : 2 ≤ N) (fee : C*d*(L+1) ≤ N^2)
    (le : 2*C*d ≤ J) (time : J*s ≤ N^3) :
    C*d*(s+L+1) ≤ N^3 := by
  have ex := Nat.mul_le_mul_right (N^2) np
  have bill := Nat.mul_le_mul_right s le
  nlinarith only [ex,bill,time,fee]

def lump (l m K : ℕ) : ℕ := 1024*l^2*K^2*m

theorem real_fees (np : 2 ≤ N)
    (fee : lump l m K*d*(L+1) ≤ N^2)
    (le : 2*lump l m K*d ≤ J) (time : J*s ≤ N^3) :
    1024*(l:ℝ)^2*d*K*((m:ℝ)/(N:ℝ)^2)*(s+L+1) ≤ N ∧
    1024*(l:ℝ)^2*d*(K:ℝ)^2*((m:ℝ)/(N:ℝ)^2)*(L+1) ≤ 1 := by
  have all := both_pay np fee le time
  have little : 1024*l^2*d*K*m*(s+L+1) ≤ N^3 := by
    have z := Nat.mul_le_mul_left (1024*l^2*d*m*(s+L+1))
      (show K ≤ K^2 by exact Nat.le_self_pow (by decide) _)
    unfold lump at all
    nlinarith only [z,all]
  have h : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have a : 1024*(l:ℝ)^2*d*K*m*(s+L+1) ≤ (N:ℝ)^3 := by exact_mod_cast little
  have b : 1024*(l:ℝ)^2*(K:ℝ)^2*m*d*(L+1) ≤ (N:ℝ)^2 := by
    unfold lump at fee
    exact_mod_cast fee
  constructor
  · field_simp
    linarith only [a]
  · field_simp
    linarith only [b]

#print axioms real_fees

end Bridge

end Cerny180
