/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Intervals188

/-!
# Choose an actual short protected prefix from a single multiplicative interval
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

theorem sharpened [Nonempty Q] (sc : TransitiveAction δ)
    (nq : n = Fintype.card Q) (lim : n ≤ 2^(2^h:ℕ))
    (thin : 300*(best δ U-best δ V) ≤ best δ V)
    (ramp : 2^(h+1)*(U+2*n^2) ≤ W+2*n^2)
    (base : n^2 ≤ W) (cap : 2*W ≤ V) :
    ∃ p : List A, p.length ≤ 7*W ∧ Hard δ (out δ p) (8*(n:ℝ)/V) := by
  have np : 0 < n := nq.symm ▸ Fintype.card_pos
  have vp : 0 < V := by
    have : 0 < n^2 := by positivity
    omega
  obtain ⟨p,len,_,est⟩ := stable_window sc nq lim thin ramp
  have price : (0:ℝ) < 4*(n:ℝ)/V := by positivity
  have start : (p.length:ℝ) ≤ W := by exact_mod_cast len
  have cover (u : List A) :
      V * ((out δ p).card - (go δ (out δ p) u).card) ≤ 4*n*(6*W+u.length) := by
    by_cases small : W+u.length ≤ V
    · have h := est [] u (by simpa using small)
      rw [List.nil_append,out_append,List.length_nil] at h
      have q := (Nat.sub_le (best δ W) (best δ V)).trans ((best_bound δ W).trans nq.ge)
      apply h.trans
      calc
        _ ≤ (4*(6*W+u.length))*n :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) q
        _ = _ := by ring
    have q := (Nat.sub_le (out δ p).card (go δ (out δ p) u).card).trans
      ((card_le_univ _).trans nq.ge)
    exact (Nat.mul_le_mul_left V q).trans (by nlinarith [Nat.mul_le_mul_left n (show V ≤ 4*(6*W+u.length) by omega)])
  have loss (u : List A) :
      ((out δ p).card:ℝ) - (go δ (out δ p) u).card ≤
       6*(4*(n:ℝ)/V)*W + (4*(n:ℝ)/V)*u.length := by
    have h₁ := cover u
    have k : V * (out δ p).card ≤ 4*n*(6*W+u.length) + V * (go δ (out δ p) u).card :=
      Nat.sub_le_iff_le_add.mp (by rwa [← Nat.mul_sub])
    have c : (V:ℝ) * (out δ p).card ≤
        4*(n:ℝ)*(6*W+(u.length:ℝ)) + V * (go δ (out δ p) u).card := by exact_mod_cast k
    field_simp
    linarith only [c]
  obtain ⟨v,l,_,guard⟩ := Cerny182.Window.sharpen price start loss
  rw [show 2*(4*(n:ℝ)/V) = 8*(n:ℝ)/V by ring] at guard
  exact ⟨v,by exact_mod_cast l,guard⟩

#print axioms sharpened
end Rates

end Cerny188
