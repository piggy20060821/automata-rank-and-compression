/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Reach166

/-!
# Keeping every protected state through the paid time
-/

@[expose] public section

namespace Cerny166.Pressure

open Cerny104

variable {m L V t : ℕ} [NeZero m] [NeZero L]
    {σ : Equiv.Perm (Fin m)} {Y : Finset (Fin m)} {l : List (Step m)} {w : List Bool}

/-- A point in the full image, with its original-state witness. -/
def Present (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (w : List Bool)
    (x : State m L) : Prop :=
  ∃ z, run (act σ Y L) w z = x

theorem Present.push {x : State m L} (h : Present σ Y w x) (u : List Bool) :
    Present σ Y (w ++ u) (run (act σ Y L) u x) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨z, by rw [run_cat, Function.comp_apply]⟩

/-- The list is a reverse history on anchors. Core states follow the literal word w. -/
structure Ready (V : ℕ) (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m))
    (L : ℕ) [NeZero L] (w : List Bool) (l : List (Step m)) : Prop where
  cost : l.length * (17 * m + 2) ≤ w.length
  pins : ∀ i : Fin L, Present σ Y w (q m i)
  gear : Present σ Y w (G L 0)
  outer : ∀ x, Survives V σ Y l x → Present σ Y w (Oa L x)

theorem ready_nil : Ready V σ Y L [] [] :=
  ⟨by simp, fun i ↦ ⟨q m i, rfl⟩, ⟨G L 0, rfl⟩, fun x _ ↦ ⟨Oa L x, rfl⟩⟩

theorem Ready.advance (hw : Ready V σ Y L w l) (n : ℕ) (i : Fin L) :
    Present σ Y (w ++ block n) (next m i) := by
  have h := (hw.pins i).push (block n)
  rw [block_q] at h
  exact h

theorem Ready.first (hw : Ready V σ Y L w l) (hg : Good V t σ Y) (n : ℕ)
    (ht : (w ++ block n).length < (t + 2) * (17 * m + 2)) :
    Present σ Y (w ++ block n) (q m (0 : Fin L)) := by
  by_cases ha : n % (20 * m) = 18 * m
  · have hcost : 17 * m + 2 ≤ n + 1 := by
      have hm := NeZero.pos m
      have := Nat.mod_le n (20 * m)
      omega
    have hl : l.length ≤ t := by
      rw [List.length_append, block_length] at ht
      by_contra! hgt
      have hbad := Nat.mul_le_mul_right (17 * m + 2) (show t + 1 ≤ l.length from hgt)
      have hpaid := hw.cost
      rw [Nat.succ_mul] at hbad
      rw [show t + 2 = (t + 1).succ by rfl, Nat.succ_mul, Nat.succ_mul] at ht
      omega
    obtain ⟨x, hx, hs⟩ := hg l hl
    have h := (hw.outer x hs).push (block n)
    rw [last_active n ha x hx] at h
    exact h
  · have h := hw.gear.push (block n)
    simp only [block_G, ha, ite_false] at h
    exact h

theorem Ready.more (hw : Ready V σ Y L w l) (hrows : Rows V σ) (hg : Good V t σ Y)
    (n : ℕ) (ht : (w ++ block n).length < (t + 2) * (17 * m + 2)) :
    Ready V σ Y L (w ++ block n) (extend (Fin.ofNat (20 * m) n) l) := by
  constructor
  · rw [List.length_append, block_length]
    exact (extend_cost l n).trans (Nat.add_le_add_right hw.cost _)
  · intro i
    by_cases hi : i.val = 0
    · rw [show i = 0 from Fin.ext hi]
      exact hw.first hg n ht
    · let j : Fin L := ⟨i.val - 1, by omega⟩
      have hj : j.val + 1 = i.val := by dsimp [j]; omega
      have he : next m j = q m i := by
        unfold next
        split
        · exact congrArg (q m) (Fin.ext hj)
        · omega
      rw [← he]
      exact hw.advance n j
  · let i : Fin L := ⟨L - 1, by have := NeZero.pos L; omega⟩
    have hi : ¬ i.val + 1 < L := by
      change ¬ L - 1 + 1 < L
      omega
    have he : next m i = G L 0 := by simp only [next, hi, dite_false]
    rw [← he]
    exact hw.advance n i
  · intro x hs
    obtain ⟨z, hz, he⟩ := step_inverse (L := L) hrows n l x hs
    rw [← he]
    exact (hw.outer z hz).push _

/-- The initial ticks require no exceptional treatment. Start from the full image. -/
theorem parse (hrows : Rows V σ) (hg : Good V t σ Y) (w : List Bool)
    (ht : w.length < (t + 2) * (17 * m + 2)) :
    ∃ v n l, w = v ++ ticks n ∧ Ready V σ Y L v l := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], 0, [], rfl, ready_nil⟩
  | append_singleton w c ih =>
    have ht' : w.length < (t + 2) * (17 * m + 2) := by
      simp only [List.length_append, List.length_cons, List.length_nil] at ht
      omega
    obtain ⟨v, n, l, rfl, h⟩ := ih ht'
    cases c with
    | false =>
      rw [List.append_assoc] at ht ⊢
      exact ⟨v ++ block n, 0, _, (List.append_nil _).symm, h.more hrows hg n ht⟩
    | true =>
      refine ⟨v, n + 1, l, ?_, h⟩
      rw [List.append_assoc]
      simp only [ticks, List.replicate_succ']

/-- Every original protected label occurs in every short full image. -/
theorem all_pins (hrows : Rows V σ) (hg : Good V t σ Y) (w : List Bool)
    (ht : w.length < (t + 2) * (17 * m + 2)) (i : Fin L) :
    ∃ z, run (act σ Y L) w z = q m i := by
  obtain ⟨v, n, l, rfl, h⟩ := parse (L := L) hrows hg w ht
  have hi := (h.pins i).push (ticks n)
  rw [ticks_q] at hi
  exact hi

#print axioms all_pins

end Cerny166.Pressure
