/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Active195

/-!
# Concentrating all excess points in one fibre
-/

@[expose] public section

noncomputable section

namespace Cerny195

open Finset Cerny104 Cerny105 Cerny137
open scoped Classical

namespace Play

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {u v w a : List A} {P R S T : Finset Q} {x y : Q}
    {γ t b c h : ℝ} {p : I → ℝ} {Y : I → Finset Q} {W : I → List A}

variable {k : ℕ}

theorem add_jump (hk : 2 ≤ k) (x y : ℕ) :
    (x+1).choose k + (y+1).choose k ≤ (x+y+1).choose k := by
  cases k with
  | zero => omega
  | succ j =>
    induction y with
    | zero => rw [Nat.choose_eq_zero_of_lt (show 0+1 < j+1 by omega),add_zero,add_zero]
    | succ y ih =>
      rw [Nat.choose_succ_succ' (y+1), ← Nat.add_assoc x y 1,
        Nat.choose_succ_succ' (x+y+1)]
      have m := Nat.choose_le_choose j (show y+1 ≤ x+y+1 by omega)
      omega

theorem many_jump (hk : 2 ≤ k) (R : Finset Q) (d : Q → ℕ) :
    ∑ i ∈ R, (d i+1).choose k ≤ ((∑ i ∈ R, d i)+1).choose k := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert x R h ih =>
    rw [sum_insert h,sum_insert h]
    exact (Nat.add_le_add_left ih _).trans (add_jump hk _ _)

theorem jump_saving (hk : 2 ≤ k) (R : Finset Q) (d : Q → ℕ)
    (hd : ∀ x ∈ R, 0 < d x) :
    ∑ i ∈ R, (d i).choose k ≤ ((∑ i ∈ R, d i)-R.card+1).choose k := by
  have e : ∑ i ∈ R, (d i - 1 + 1) = ∑ i ∈ R, d i :=
    sum_congr rfl (fun x hx ↦ Nat.sub_add_cancel (hd x hx))
  have s : (∑ i ∈ R, d i)-R.card = ∑ i ∈ R, (d i - 1) := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at e
    omega
  rw [s]
  refine le_trans (b:=∑ i ∈ R, (d i - 1 + 1).choose k) ?_
    (many_jump hk R (fun i ↦ d i - 1))
  exact le_of_eq (sum_congr rfl (fun i hi ↦ by rw [Nat.sub_add_cancel (hd i hi)]))

#print axioms jump_saving

end Play

end Cerny195
