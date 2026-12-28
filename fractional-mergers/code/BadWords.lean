/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import EscapeProbability
public import Mathlib.Data.Fintype.BigOperators

/-!
# One bound for all possible short reset words
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {d L B j : ℕ}
  [NeZero L] [NeZero B] (m : Selector V d) (o : V)

def Short (L B j : ℕ) [NeZero L] [NeZero B] (A : Finset V) :=
  ∃ w : List Bool, w.length < (j+1)*L ∧
    (out (machine (L:=L) (B:=B) m A o) w).card = 1

def risk (M L j : ℕ) (q : ℝ) :=
  ((2:ℝ)^((j+1)*L) * M) * tailMiss M j q

theorem pad {A : Finset V} (bad : Short m o L B j A) :
    ∃ w : List.Vector Bool ((j+1)*L-1),
      (out (machine (L:=L) (B:=B) m A o) w.val).card = 1 := by
  obtain ⟨v,len,hv⟩ := bad
  let more := List.replicate ((j+1)*L-1-v.length) false
  have n : (v++more).length = (j+1)*L-1 := by
    simp only [List.length_append,more,List.length_replicate]
    omega
  refine ⟨⟨v++more,n⟩,?_⟩
  change (out (machine (L:=L) (B:=B) m A o) (v++more)).card = 1
  rw [out_append]
  apply le_antisymm ((go_le ..).trans_eq hv)
  exact card_pos.mpr ((card_pos.mp (by rw [hv]; decide)).image _)

theorem risk_bound {p : ℝ} (hp : Coin p) :
    average p (fun A ↦ mark (Short m o L B j A)) ≤ risk (Fintype.card V) L j (1-p) := by
  let Word := List.Vector Bool ((j+1)*L-1)
  let F (a : Word × V) (A : Finset V) :=
    ∀ x, x ≠ a.2 → ∃ f ∈ schedule m (0:Fin L) a.1.val, f x ∈ A
  refine (union_bound hp univ (Short m o L B j) F ?_ (t:=tailMiss (Fintype.card V) j (1-p)) ?_).trans ?_
  · intro A bad
    obtain ⟨w,hw⟩ := pad m o bad
    obtain ⟨x,hit⟩ := reset_hits m A o w.val hw
    exact ⟨(w,x),mem_univ _,hit⟩
  · rintro ⟨w,x⟩ _
    have small : (schedule m (0:Fin L) w.val).length ≤ j := by
      have c := schedule_cost m w.val (0:Fin L)
      rw [Fin.val_zero,zero_add,w.property] at c
      by_contra! over
      have h := Nat.mul_le_mul_right L over
      have pos := Nat.mul_pos (Nat.succ_pos j) (NeZero.pos L)
      exact (Nat.sub_lt pos (by decide : 0 < 1)).not_ge (h.trans c)
    exact hit_many hp _ x (schedule_perm m _ _) small
  unfold risk
  rw [card_univ,Fintype.card_prod]
  unfold Word
  rw [card_vector,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have nn : 0 ≤ tailMiss (Fintype.card V) j (1-p) := (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (Nat.cast_nonneg _)) nn

#print axioms risk_bound

end Binary
end Cerny195
