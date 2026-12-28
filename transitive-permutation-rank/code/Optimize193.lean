/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Accuracy193

/-!
# Optimizing the integer scale with no cutoff in the order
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

omit [Fintype Q] [DecidableEq Q] in
theorem between (n : ℕ) (pd : 0 < d) :
    ∃ s : ℕ, n < 64*(s+1)^14*d^4 ∧ (s = 0 ∨ 64*s^14*d^4 ≤ n) := by
  let P := fun s : ℕ ↦ n < 64*(s+1)^14*d^4
  have ex : ∃ s, P s := by
    refine ⟨n,?_⟩
    calc
      n < n+1 := Nat.lt_succ_self _
      _ ≤ (n+1)^14 := Nat.le_self_pow (by decide) _
      _ ≤ 64*(n+1)^14 := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  rcases tag : Nat.find ex with _|j
  · exact Or.inl rfl
  right
  have small : j < Nat.find ex := by omega
  exact not_lt.mp (Nat.find_min ex small)

omit [Fintype Q] [DecidableEq Q] in
theorem optimize (limit : n < 64*(s+1)^14*d^4)
    (cost : (s+1)*l ≤ b*n^3) :
    l^14 ≤ 64*b^14*n^41*d^4 := by
  by_cases nz : n = 0
  · subst n
    have h : l = 0 := by
      have p := Nat.le_mul_of_pos_left l (Nat.succ_pos s)
      have e : (s+1)*l = 0 := Nat.eq_zero_of_le_zero (by simpa using cost)
      exact Nat.eq_zero_of_le_zero (p.trans e.le)
    simp [h]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero nz)
  calc
    _ ≤ l^14*(64*(s+1)^14*d^4) := Nat.mul_le_mul_left _ limit.le
    _ = 64*((s+1)*l)^14*d^4 := by rw [mul_pow]; ring
    _ ≤ 64*(b*n^3)^14*d^4 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cost 14))
    _ = _ := by rw [mul_pow]; ring

#print axioms between
#print axioms optimize

end Activity

end Cerny193
