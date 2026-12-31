/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Board202

/-!
# The range and the phase of a column register update
-/

@[expose] public section

noncomputable section

namespace Cerny202.Copies

open Finset
open scoped Classical

namespace Board

variable {m : ℕ} [NeZero m] (B : Board m) {D : Fin m}
open scoped Fin.NatCast

/-- Both registers occupied at the endpoint store a complete turn. -/
def phase (D : Fin m) : ℕ :=
  if D = B.p ∧ B.w ∧ B.p ∈ B.X then m else (D-B.p).val

omit [NeZero m] in
theorem phase_le (D : Fin m) : B.phase D ≤ m := by
  unfold phase
  split
  · exact le_rfl
  exact Nat.le_of_lt (Fin.isLt _)

theorem phase_cast (D : Fin m) : ((B.phase D : ℕ) : Fin m) = D-B.p := by
  unfold phase
  split
  · rename_i e
    rw [e.1,sub_self,Fin.natCast_self]
  exact Fin.cast_val_eq_self _

omit [NeZero m] in
theorem phase_lt (D : Fin m) (h : ¬ (B.w ∧ B.p ∈ B.X)) : B.phase D < m := by
  unfold phase
  rw [ite_eq_right (fun e ↦ h e.2)]
  exact Fin.isLt _

theorem phase_pos (D : Fin m) (h : B.w ∧ B.p ∈ B.X) : 0 < B.phase D := by
  unfold phase
  split
  · exact NeZero.pos _
  · rename_i hn
    by_contra! h0
    have e : D-B.p = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    exact hn ⟨sub_eq_zero.mp e,h⟩

theorem congruent (k a : ℕ) {E : Fin m} (h : D.val + a = E.val) :
    B.phase D + k + a ≡ (B.next k).phase E [MOD m] := by
  have e : ((B.phase D+k+a : ℕ) : Fin m) =
      (((B.next k).phase E : ℕ) : Fin m) := by
    have z : D + (a : Fin m) = E := by
      have z := congrArg (fun t : ℕ ↦ (t : Fin m)) h
      simp only [castSum,Fin.cast_val_eq_self] at z
      exact z
    rw [castSum,castSum,phase_cast,phase_cast,next_p,ptr,← z]
    abel
  exact (Fin.val_natCast _ _).symm.trans ((congrArg Fin.val e).trans (Fin.val_natCast _ _))

/-- A range bound on every occupied column. -/
def covers (D : Fin m) : Prop := ∀ x ∈ B.support, x.val ≤ D.val

/-- The endpoint is increased only for an actual write beyond the previous range. -/
def front (D : Fin m) (k : ℕ) : Fin m :=
  if B.read k ∧ D.val < (B.ptr k).val then B.ptr k else D

theorem front_ge (D : Fin m) (k : ℕ) : D.val ≤ (B.front D k).val := by
  unfold front
  split
  · rename_i h
    exact h.2.le
  exact le_rfl

theorem front_covers {k : ℕ} (h : B.covers D) :
    (B.next k).covers (B.front D k) := by
  intro x hx
  rcases B.next_mem.mp hx with hx | ⟨rfl,rd⟩
  · exact (h _ ((B.mem).mpr (Or.inl hx))).trans (B.front_ge D k)
  unfold front
  split
  · exact le_rfl
  · rename_i hn
    exact Nat.le_of_not_gt (fun gt ↦ hn ⟨rd,gt⟩)

theorem front_le (k : ℕ) (h : B.covers D) :
    (B.front D k).val ≤ D.val + k/(m-1) := by
  unfold front
  split
  · rename_i e
    have z := h _ (B.source_mem e.1)
    have l := Nat.mod_le
      ((B.ptr k - ((k/(m-1) : ℕ) : Fin m)).val + (((k/(m-1) : ℕ) : Fin m)).val) m
    rw [← Fin.val_add,sub_add_cancel] at l
    rw [Fin.val_natCast] at l
    exact l.trans (Nat.add_le_add z (Nat.mod_le _ _))
  exact Nat.le_add_right _ _

theorem front_phase (k : ℕ) (h : B.covers D)
    (lt : D.val < (B.front D k).val) : (B.next k).phase (B.front D k) = 0 := by
  by_cases hc : B.read k ∧ D.val < (B.ptr k).val
  · rw [front,ite_eq_left hc] at lt ⊢
    have e : B.ptr k ∉ B.X :=
      fun t ↦ Nat.not_le.mpr lt (h _ ((B.mem).mpr (Or.inl t)))
    simp [phase,e]
  rw [front,ite_eq_right hc] at lt
  exact absurd lt (lt_irrefl _)

theorem zero_phase (h : B.covers D) : (B.next 0).phase (B.front D 0) = B.phase D := by
  have p : B.ptr 0 = B.p := by rw [ptr,Fin.natCast_zero,sub_zero]
  have r : B.read 0 ↔ B.w := by simp [read]
  have f : B.front D 0 = D := by
    unfold front
    split
    · rename_i ht
      have e := h B.p ((B.mem).mpr (Or.inr ⟨rfl,r.mp ht.1⟩))
      exact absurd (p ▸ ht.2 : D.val < B.p.val) (Nat.not_lt.mpr e)
    rfl
  simp [f,phase,next_bit,p,r,and_comm]

#print axioms front_phase
end Board

end Cerny202.Copies
