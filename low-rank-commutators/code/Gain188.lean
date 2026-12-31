/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rate188

/-!
# A superpolylogarithmic speedup with an explicit finite cutoff
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open Cerny173.Scale Cerny174.Events Cerny177.Short Cerny180.Thin
open scoped Classical
namespace Rates

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {p z : List A} {a b d h k m n H K L U V W J B C R T : ℕ}

variable {e : ℕ}

theorem ratio_power (ep : 20 ≤ e) (dp : d ≤ 2^e) (kp : K ≤ 2^e) :
    ratio (2^e) d K e ≤ 2^(7*e) := by
  have big : ratio (2^e) d K e ≤
      64*(1024*(2^e)^2*2^e*(2^e)^2)*(2^(e+1)*4) := by
    unfold ratio cost
    gcongr; norm_num
  apply big.trans
  calc
    _ = 2^(6*e+19) := by rw [pow_succ 2 e,pow_add 2 (6*e) 19,Nat.mul_comm 6 e,pow_mul];ring
    _ ≤ 2^(7*e) := Nat.pow_le_pow_right (by decide) (by omega)

theorem allowance (ep : 20 ≤ e) (dp : d ≤ 2^e) (kp : K ≤ 2^e) :
    2*2^e*ratio (2^e) d K e^(300*(e+1)) ≤ 2^(2500*e^2) := by
  have up := Nat.pow_le_pow_left (ratio_power ep dp kp) (300*(e+1))
  apply (Nat.mul_le_mul_left (2*2^e) up).trans
  rw [← pow_mul,show (2:ℕ)*2^e=2^(e+1) by rw [pow_succ'],← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem gain [Nonempty Q] (sc : TransitiveAction δ) (nq : n = Fintype.card Q)
    (ep : 20 ≤ e) (small : n ≤ 2^(2^e:ℕ))
    (dlo : 1 ≤ d) (klo : 1 ≤ K) (dhi : d ≤ 2^e) (khi : K ≤ 2^e)
    (det : Attack δ z L d K)
    (room : 2^(2500*e^2)*(n+L+1) ≤ n^2) :
    ∃ w : List A, (out δ w).card ≤ (out δ z).card ∧ 2^e*w.length < n^3 := by
  have pos : 1 ≤ (2:ℕ)^e := Nat.one_le_iff_ne_zero.mpr (by positivity)
  apply speed sc nq small (Nat.succ_pos e) (by rw [pow_succ']) pos dlo klo det
  rw [← Nat.mul_assoc, Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ (allowance ep dhi khi)).trans room

#print axioms gain

end Rates

end Cerny188
