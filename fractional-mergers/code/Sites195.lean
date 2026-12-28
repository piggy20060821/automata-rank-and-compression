/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Spend195

/-!
# Marginal and simultaneous prices for fixed sets of origins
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

def fresh (δ : A → Q → Q) (S : Finset Q) (x : Q) (w : List A) : ℝ :=
  if run δ w x ∈ go δ S w then 0 else 1

theorem fresh_add (δ : A → Q → Q) (S : Finset Q) (x : Q) (w : List A) :
    ((go δ (insert x S) w).card : ℝ) = (go δ S w).card + fresh δ S x w := by
  unfold fresh go
  rw [image_insert]
  split
  next h => rw [insert_eq_of_mem h,add_zero]
  next h => rw [card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]

theorem shift_row (δ : A → Q → Q) (p : I → ℝ) (W : I → List A) (l : Law p)
    (t γ b : ℝ) (S T : Finset Q) :
    avg p (fun i ↦ ((go δ T (W i)).card : ℝ) - (go δ S (W i)).card) =
      t * ((T.card:ℝ) - S.card) + debit δ t γ b p W S - debit δ t γ b p W T := by
  simp only [debit,pay,avg_sub,avg_add,l.constant]
  ring

namespace Balance

theorem change (H : Balance δ t γ b p Y W) (S T : Finset Q) :
    avg p (fun i ↦ ((go δ T (W i)).card : ℝ) - (go δ S (W i)).card) ≤
      t * ((T.card:ℝ) - S.card) + debit δ t γ b p W S := by
  rw [shift_row δ p W H.law t γ b]
  exact sub_le_self _ (H.debit_nn T)

theorem missed (H : Balance δ t γ b p Y W) (tp : 0 ≤ t) (S : Finset Q) (x : Q) :
    avg p (fun i ↦ fresh δ S x (W i)) ≤ t + debit δ t γ b p W S := by
  have add := H.change S (insert x S)
  simp only [fresh_add,add_sub_cancel_left] at add
  refine add.trans (add_le_add_left ?_ _)
  have e : ((insert x S).card:ℝ) ≤ S.card+1 := by exact_mod_cast card_insert_le x S
  exact mul_le_of_le_one_right tp (by linarith)

theorem private_label (H : Balance δ t γ b p Y W) (hx : x ∈ S) :
    t - debit δ t γ b p W S ≤ avg p (fun i ↦ fresh δ (S.erase x) x (W i)) := by
  have del := H.change S (S.erase x)
  have e (w : List A) : (go δ S w).card = ((go δ (S.erase x) w).card:ℝ) +
      fresh δ (S.erase x) x w := by
    simpa only [insert_erase hx] using fresh_add δ (S.erase x) x w
  have co : ((S.erase x).card:ℝ)+1 = S.card := by
    exact_mod_cast card_erase_add_one hx
  simp only [avg_sub,e,avg_add] at del
  rw [show ((S.erase x).card:ℝ) - S.card = -1 by linarith] at del
  linarith only [del]

end Balance

#print axioms Balance.missed
#print axioms Balance.private_label

end Play

end Cerny195
