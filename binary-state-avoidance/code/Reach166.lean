/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Gate166

/-!
# Survival implies an actual incoming trajectory
-/

@[expose] public section

namespace Cerny166.Pressure

open Cerny104

variable {m V t : ℕ} [NeZero m] {σ : Equiv.Perm (Fin m)} {Y : Finset (Fin m)}

/-- One cheap inverse shift can be placed in the first step. -/
def move (d : Fin m) : List (Step m) → List (Step m)
  | [] => []
  | s :: l => (d + s.1, s.2) :: l

omit [NeZero m] in
@[simp] theorem length_move (l : List (Step m)) (d : Fin m) :
    (move d l).length = l.length := by cases l <;> rfl

theorem survives_move (l : List (Step m)) (d x : Fin m) :
    Survives V σ Y (move d l) x ↔ Survives V σ Y l (x + d) := by
  cases l with
  | nil => simp [Survives, move]
  | cons s l => simp only [Survives, move, back, add_assoc]

def extend (u : RingPos m) (l : List (Step m)) : List (Step m) :=
  if Expensive u then (0, u) :: l else move (-shift u) l

def Rows (V : ℕ) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ z : Fin m, (σ z).val / V = z.val / V

theorem expensive_cost (n : ℕ) (h : Expensive (Fin.ofNat (20 * m) n)) :
    17 * m + 2 ≤ n + 1 := by
  have he := h.1
  rw [Fin.val_ofNat] at he
  have := Nat.mod_le n (20 * m)
  omega

theorem extend_cost (l : List (Step m)) (n : ℕ) :
    (extend (Fin.ofNat (20 * m) n) l).length * (17 * m + 2) ≤
      l.length * (17 * m + 2) + (n + 1) := by
  unfold extend
  split
  next he =>
    rw [List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add_left (expensive_cost n he) _
  next =>
    rw [length_move]
    omega

variable {L : ℕ} [NeZero L]

theorem step_inverse (hrows : Rows V σ) (n : ℕ) (l : List (Step m)) (x : Fin m)
    (hs : Survives V σ Y (extend (Fin.ofNat (20 * m) n) l) x) :
    ∃ z, Survives V σ Y l z ∧ run (act σ Y L) (block n) (Oa L z) = Oa L x := by
  let u := Fin.ofNat (20 * m) n
  change Survives V σ Y (extend u l) x at hs
  by_cases hexp : Expensive u
  · simp only [extend, hexp, ite_true, Survives, back, add_zero] at hs
    obtain ⟨hclear, hy, hprev⟩ := hs
    refine ⟨_, hprev, ?_⟩
    rw [block_Oa]
    change (if Reads u (query σ u x - shift u + shift u) then
      if query σ u x - shift u + shift u ∈ Y then q m 0
      else Oa L (σ.symm (query σ u x - shift u + shift u))
      else Oa L (query σ u x - shift u + shift u)) = _
    rw [sub_add_cancel]
    by_cases hread : Reads u x
    · have hh := (hclear (σ x) (hrows x)).mpr hread
      simp only [query, hread, ite_true, hh, hy hread, ite_false, Equiv.symm_apply_apply]
    · simp only [query, hread, ite_false]
  · rw [extend, ite_eq_right_iff.mpr (fun h ↦ (hexp h).elim), survives_move] at hs
    refine ⟨_, hs, ?_⟩
    rw [block_Oa]
    have hn := mt (read_expensive u x) hexp
    change (if Reads u (x + -shift u + shift u) then
      if x + -shift u + shift u ∈ Y then q m 0
      else Oa L (σ.symm (x + -shift u + shift u))
      else Oa L (x + -shift u + shift u)) = _
    simp only [add_assoc, neg_add_cancel, add_zero, hn, ite_false]

theorem last_active (n : ℕ) (h : n % (20 * m) = 18 * m) (x : Fin m) (hx : x ∈ Y) :
    run (act σ Y L) (block n) (Oa L x) = q m 0 := by
  have hu : (Fin.ofNat (20 * m) n).val = 18 * m := h
  rw [block_Oa]
  simp only [active_shift hu, add_zero, active_read hu x, hx, ite_true]

#print axioms step_inverse
#print axioms extend_cost

end Cerny166.Pressure
