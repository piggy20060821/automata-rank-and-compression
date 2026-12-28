/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Delete192
public import Entry176

/-!
# Charging the successive rank decreases and the final pairs
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Many

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two
variable {I J : Type*} [Fintype I] [Fintype J]

open Cerny176.Traces Cerny173

variable {P : Protocol δ q L I J} {π : I → ℝ} {s : ℕ}

theorem small_end (z p : List A) (low : s*(out δ p).card ≤ Fintype.card Q) :
    ∃ w, (out δ w).card ≤ (out δ z).card ∧
      s*w.length ≤ s*p.length + (Fintype.card Q)^3 := by
  obtain ⟨u,goal,time⟩ := finish_rank (δ:=δ) (r:=(out δ z).card) ⟨z,le_rfl⟩ (out δ p)
  refine ⟨p++u,by rwa [out_append],?_⟩
  rw [List.length_append,Nat.mul_add]
  apply Nat.add_le_add_left
  have price : pairs (Fintype.card Q) ≤ (Fintype.card Q)^2 := by
    rw [pairs,pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have pre := time.trans (Nat.mul_le_mul price (Nat.sub_le _ _))
  calc
    _ ≤ s*((Fintype.card Q)^2*(out δ p).card) := Nat.mul_le_mul_left s pre
    _ = (Fintype.card Q)^2 * (s*(out δ p).card) := Nat.mul_left_comm ..
    _ ≤ _ := by rw [show (3:ℕ) = 2+1 from rfl,pow_succ]; exact Nat.mul_le_mul_left _ low

/-- Prepend while many images survive. Only the final pair-merging phase
appends to the current word. -/
theorem Steady.finish [Nonempty Q] (st : Steady P π) (sc : TransitiveAction δ)
    (h : Scale q (Fintype.card Q) t s) (z p : List A) :
    ∃ w, (out δ w).card ≤ (out δ z).card ∧
      s*w.length ≤ s*p.length + (out δ p).card*(2*Fintype.card Q*L)
        + (Fintype.card Q)^3 := by
  induction rank : (out δ p).card using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases done : k ≤ (out δ z).card
    · exact ⟨p,rank.le.trans done,by omega⟩
    by_cases low : s*k ≤ Fintype.card Q
    · obtain ⟨w,ok,fee⟩ := small_end z p (by rwa [rank])
      exact ⟨w,ok,by omega⟩
    obtain ⟨u,cost,drop⟩ := st.reduce sc h (z:=z) (p:=p) (by omega) (by rw [rank]; omega)
    have under := drop.trans_eq rank
    obtain ⟨w,ok,fee⟩ := ih _ under (u++p) rfl
    refine ⟨w,ok,fee.trans ?_⟩
    rw [List.length_append,Nat.mul_add]
    have pay := Nat.mul_le_mul_right (2*Fintype.card Q*L) (Nat.succ_le_of_lt under)
    rw [Nat.succ_mul] at pay
    omega

#print axioms Steady.finish

end Many

end Cerny192
