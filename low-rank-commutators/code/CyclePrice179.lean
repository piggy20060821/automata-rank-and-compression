/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Active179
public import PriceSample179

/-!
# The cost of a finite family of visible periods after an unrestricted preparation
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

variable {I : Type*} [Fintype I] {c : I → ℕ → ℝ}

theorem Tracks.price (same : Tracks P c) (width : ∀ d ∈ P, 0 < d ∧ d ≤ n)
    (few : P.card ≤ K) {E Y : ℝ} (base : (Y-x)^2 ≤ E)
    (late : ∀ j, n ≤ j → j ≤ (2*K+1)*n → ((∑ i, c i j)-x)^2 ≤ E) :
    ((∑ i, c i 0)-Y)^2 ≤ (4:ℝ)^(K+1)*E := by
  have le := same.back (x:=x) (e:=Real.sqrt E) width (by
    intro j lo hi
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact late j lo (hi.trans (Nat.mul_le_mul_right n (by omega))))
  have b : |x-Y| ≤ Real.sqrt E := Real.le_sqrt_of_sq_le (by
    rw [sq_abs,sub_sq_comm]; exact base)
  have q : |(∑ i,c i 0)-Y| ≤ 2^(K+1)*Real.sqrt E := by
    have h := abs_sub_le (∑ i,c i 0) x Y
    have m := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.add_le_add_right few 1)
    linarith only [le,b,h,mul_le_mul_of_nonneg_right m (Real.sqrt_nonneg E)]
  have u := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs,mul_pow,Real.sq_sqrt ((sq_nonneg _).trans base),← pow_mul,
    Nat.mul_comm, pow_mul, show (2:ℝ)^2 = 4 by norm_num] at u
  exact u

/-- The cost of the preparation u is paid only once, independently of
the number of states. Only periods touched by the terminal reading enter K. -/
theorem Accurate.virtual_price (a : Accurate δ v y f T ε)
    (small : (active δ b (t++v) y).card ≤ K)
    (pay : lengthCost u + t.length + (2*(K:ℝ)+1)*Fintype.card Q ≤ T) :
    (virtualAt δ (ret (δ b)) (act δ u f) (t++v) y - act δ (u++t++v) f y)^2 ≤
      (4:ℝ)^(K+1)*ε^2*(lengthCost u + t.length + (2*(K:ℝ)+1)*Fintype.card Q) := by
  let L := lengthCost u + t.length + (2*(K:ℝ)+1)*Fintype.card Q
  have bound (w : List A) (lw : lengthCost w ≤ L) :
      (act δ (w++v) f y - act δ v f y)^2 ≤ ε^2*L :=
    (a w (lw.trans pay)).trans (mul_le_mul_of_nonneg_left lw (sq_nonneg _))
  have base := bound (u++t) (by
    unfold L lengthCost
    rw [List.length_append,Nat.cast_add]
    linarith only [show 0 ≤ (2*(K:ℝ)+1)*Fintype.card Q by positivity])
  rw [← tracks_initial,mul_assoc]
  apply (tracks δ b (t++v) y (act δ u f)).price (active_width δ b (t++v) y) small base
  intro j lo hi
  rw [tracks_late δ b (t++v) y (act δ u f) j lo,← act_cat]
  have lc : lengthCost (u++List.replicate j b++t) ≤ L := by
    have le : (j:ℝ) ≤ (2*(K:ℝ)+1)*Fintype.card Q := by exact_mod_cast hi
    unfold L lengthCost
    simp only [List.length_append,List.length_replicate,Nat.cast_add]
    linarith only [le]
  simpa only [List.append_assoc] using bound _ lc

#print axioms Tracks.price
#print axioms Accurate.virtual_price

end Cerny179.Priced
