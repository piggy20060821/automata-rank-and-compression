/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Bank193
public import Fresh193

/-!
# An integer step by comparing all detectors simultaneously
-/

@[expose] public section

noncomputable section

namespace Cerny193.Activity

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny150
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F : Finset Q} {u v w : List A}
    {n m k j t H L B J K T G N C : ℕ}
    {I : Type*} {P R Z : Finset I} {p : I → ℝ} {W : I → List A} {M : I → Finset Q}


variable {D : Finset (List A)}

/-- Enough indices are still inactive to offset the possible loss on the old set. -/
theorem spend (pn : 0 < n) (pg : 0 < G)
    (room : 64*k^2*G ≤ n) (many : n ≤ 8*k^2*(m+t))
    (small : t ≤ 4*G) (short : J ≤ n) (cap : H ≤ 4*(k+1)*G) :
    J*H < 128*k^2*(k+1)*G*m := by
  have free : n ≤ 16*k^2*m := by
    linarith only [room,many,Nat.mul_le_mul_left (16*k^2) small]
  calc
    _ ≤ n * (4*(k+1)*G) := Nat.mul_le_mul short cap
    _ < n * (8*(k+1)*G) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.succ_pos _)) pg) pn
    _ ≤ 16*k^2*m * (8*(k+1)*G) := Nat.mul_le_mul_right _ free
    _ = _ := by ring

/-- Once the new indices yield at least one gain each in total, the aggregate
loss on the old set is too small for all the detectors to fail. -/
theorem choose_step (pair : (P : Set I).PairwiseDisjoint M)
    (now : ∀ i, k ≤ (inv δ (M i) u).card)
    (safe : ∀ b ∈ D, ∀ i, k ≤ (inv δ (M i) (b++(v++u))).card)
    (sense : ∀ S : Finset Q, (∀ b ∈ D, k ≤ (inv δ S b).card) →
      ∃ b ∈ D, k < (inv δ S b).card)
    (z : Z = active δ k M P u) (y : Y = bank δ M Z u)
    (spared : D.card*Y.card <
      (∑ b ∈ D, (inv δ Y (b++v)).card) + (P \ Z).card) :
    ∃ b ∈ D, score δ k M P u < score δ k M P (b++(v++u)) := by
  have base : score δ k M P u + Z.card*k = Y.card := by
    rw [y,z]
    exact score_now pair now
  have sub : Z ⊆ P := z.symm ▸ active_sub
  have new := new_gain sense safe (P \ Z)
  by_contra! no
  have fail (b : List A) (hb : b ∈ D) :
      (inv δ Y (b++v)).card + score δ k M (P \ Z) (b++(v++u)) ≤ Y.card := by
    have eq := score_split (δ:=δ) (u:=u) (v:=b++v) (k:=k) pair sub
      (by simpa only [List.append_assoc] using safe b hb)
    rw [List.append_assoc,← y] at eq
    rw [← eq,← base]
    exact Nat.add_le_add_right (no b hb) _
  have h := sum_le_sum (s:=D) fail
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  exact spared.not_ge ((Nat.add_le_add_left new _).trans h)

/-- One activation step consumes a fresh law for at most one nonempty test,
selected *after* computing the old score. -/
theorem increase (pn : 0 < Fintype.card Q) (pg : 0 < G)
    (room : 64*k^2*G ≤ Fintype.card Q) (many : Fintype.card Q ≤ 8*k^2*P.card)
    (pair : (P : Set I).PairwiseDisjoint M)
    (num : D.card ≤ Fintype.card Q) (short : ∀ b ∈ D, b.length ≤ Fintype.card Q)
    (sense : ∀ S : Finset Q, (∀ b ∈ D, k ≤ (inv δ S b).card) →
      ∃ b ∈ D, k < (inv δ S b).card)
    (fresh : ∀ Y : Finset Q, 0 < Y.card → Y.card ≤ 4*(k+1)*G →
      HasLaw δ Y (128*k^2*(k+1)*G) C)
    (now : ∀ i, k ≤ (inv δ (M i) u).card) (cap : score δ k M P u ≤ 4*G)
    (safe : ∀ w : List A, w.length ≤ C+Fintype.card Q+u.length →
      ∀ i, k ≤ (inv δ (M i) w).card) :
    ∃ w : List A, w.length ≤ C+Fintype.card Q+u.length ∧
      score δ k M P u < score δ k M P w := by
  let Z := active δ k M P u
  let Y := bank δ M Z u
  have small : Z.card ≤ 4*G := active_small.trans cap
  have size : Y.card ≤ 4*(k+1)*G := by
    rw [show Y.card = score δ k M P u + Z.card*k from (score_now pair now).symm]
    linarith only [cap, Nat.mul_le_mul_right k small]
  have much := spend pn pg room (show Fintype.card Q ≤ 8*k^2*((P \ Z).card+Z.card) by
    rw [card_sdiff_add_card_eq_card (show Z ⊆ P from active_sub)]
    exact many) small num size
  obtain ⟨v,hv,sum⟩ := spare pn much fun p ↦ fresh Y p size
  have cost (b) (hb : b ∈ D) : (b++(v++u)).length ≤ C+Fintype.card Q+u.length := by
    simp only [List.length_append]
    have := short b hb
    omega
  obtain ⟨b,hb,high⟩ := choose_step pair now (fun b hb ↦ safe _ (cost b hb))
    sense rfl rfl sum
  exact ⟨_,cost b hb,high⟩

end Cerny193.Activity
