/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Optimize193

/-!
# A strict power saving from menus of short words for small subsets
-/

@[expose] public section

noncomputable section

namespace Cerny193

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Activity

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t s g d r H M N G B J₀ T₀ : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two Cerny149 Cerny150
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Individual near-uniform laws can differ for each small set.
Only test sizes at the indicated scales are charged. -/
def Supply (δ : A → Q → Q) (d : ℕ) : Prop :=
  ∀ s : ℕ, 0 < s → 64*s^14*d^4 ≤ Fintype.card Q → TestBudget δ d s

/-- Integer formulation of an O(n^(41/14) d^(2/7)) bound. -/
def Price (n d l : ℕ) : Prop := l^14 ≤ 64*40990^14*n^41*d^4

theorem Supply.rank (h : Supply δ d) (pd : 0 < d) (sc : TransitiveAction δ)
    (z : List A) :
    ∃ w, (out δ w).card ≤ (out δ z).card ∧ Price (Fintype.card Q) d w.length := by
  obtain ⟨s,upper,low⟩ := between (Fintype.card Q) pd
  by_cases zero : s = 0
  · obtain ⟨w,ok,fee⟩ := Cerny192.Many.small_end (δ:=δ) (s:=1) z []
      (by rw [one_mul]; exact card_le_univ _)
    refine ⟨w,ok,optimize upper ?_⟩
    simp only [List.length_nil,one_mul,zero_add] at fee
    rw [zero,zero_add,one_mul]
    exact fee.trans (Nat.le_mul_of_pos_left _ (by decide))
  have ps := Nat.pos_of_ne_zero zero
  obtain ⟨w,ok,fee⟩ := (h s ps (low.resolve_left zero)).rank sc z ps pd
    (low.resolve_left zero)
  refine ⟨w,ok,optimize upper ?_⟩
  calc
    _ ≤ (2*s)*w.length := Nat.mul_le_mul_right _ (by omega)
    _ = 2*(s*w.length) := Nat.mul_assoc ..
    _ ≤ 2*(20495*(Fintype.card Q)^3) := Nat.mul_le_mul_left 2 fee
    _ = _ := (Nat.mul_assoc ..).symm

theorem of_permutations (h : ST δ) (hd : Fintype.card Q < 2^d) :
    Supply δ d := fun _ _ _ S pos _ _ t ↦ h.balance S pos t hd

theorem transitive_power (h : ST δ) (z : List A) :
    ∃ w, (out δ w).card ≤ (out δ z).card ∧
      Price (Fintype.card Q) (Nat.log 2 (Fintype.card Q)+1) w.length :=
  (of_permutations h (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)).rank
    (Nat.succ_pos _) h.sc z

#print axioms Supply.rank
#print axioms transitive_power

end Activity

end Cerny193
