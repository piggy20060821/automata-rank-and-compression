/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ShortCost177

/-!
# Linear excess rank at every genuinely early prefix
-/

@[expose] public section

noncomputable section

namespace Cerny177.Short

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny173.Scale Cerny176.Traces
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w : List A} {c x b E : ℝ} {a i j k d h m n r K L U V W T B : ℕ}

/-- An attainable rank together with its cubic lower time bound. -/
def Slow (δ : A → Q → Q) (a r : ℕ) : Prop :=
  (∃ v, #(out δ v) ≤ r) ∧
  ∀ v, #(out δ v) ≤ r → (Fintype.card Q)^3 ≤ a * v.length

theorem early_rank (slow : Slow δ a r) (nq : n = Fintype.card Q)
    (pn : 0 < n) (cost : 2*a*w.length ≤ n^3) :
    n ≤ 2*a*(#(out δ w)-r) := by
  obtain ⟨v,hv,pay⟩ := finish_rank slow.1 (out δ w)
  have floor := slow.2 (w ++ v) (by rw [out_append];exact hv)
  rw [← nq,List.length_append,Nat.mul_add] at floor
  have pair : pairs (Fintype.card Q) ≤ n^2 := by
    rw [←nq,pairs,pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have off := Nat.mul_le_mul_left (2*a) (pay.trans (Nat.mul_le_mul_right _ pair))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  calc
    _ = n^3 := by ring
    _ ≤ 2*a*v.length := by
      rw [Nat.mul_assoc 2] at cost ⊢
      omega
    _ ≤ 2*a*(n^2*(#(out δ w)-r)) := off
    _ = _ := by ring

theorem rank_floor (slow : Slow δ a r) (nq : n = Fintype.card Q)
    (pn : 0 < n) (cost : 2*a*B ≤ n^3) :
    n ≤ 2*a*(best δ B-r) := by
  obtain ⟨w,hw,h⟩ := best_attain δ B
  rw [← h]
  exact early_rank slow nq pn ((Nat.mul_le_mul_left _ hw).trans cost)

theorem thin_band (slow : Slow δ a r) (nq : n = Fintype.card Q)
    (pn : 0 < n) (pa : 0 < a) (cost : 2*a*B ≤ n^3)
    (thin : 600*a*(best δ U - best δ B) ≤ n) :
    300*(best δ U - best δ B) ≤ best δ B := by
  have full := (rank_floor slow nq pn cost).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le (best δ B) r))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  exact (le_of_eq (show 2*a*(300*(best δ U-best δ B)) = 600*a*(best δ U-best δ B)
    by ring)).trans (thin.trans full)

#print axioms early_rank
#print axioms thin_band

end Cerny177.Short
