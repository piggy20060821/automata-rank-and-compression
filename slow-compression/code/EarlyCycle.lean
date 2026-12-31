/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import EarlyLoss

/-! # Attainment by the classical circular automaton -/

@[expose] public section

namespace Cerny204.ThreeSteps

open Finset Cerny202.Wide Cerny203.Wide Cerny204.Wide
open scoped Classical

/-- n = m+4. Numbering goes against the direction of the cycle. -/
def cycle (m : ℕ) : Bool → Fin (m+4) → Fin (m+4)
  | false, x => ⟨if x.val = 0 then m+3 else x.val-1, by split <;> omega⟩
  | true, x  => ⟨if x.val = 1 then 0 else x.val, by split <;> omega⟩

variable {m : ℕ}

/-- Rotation by minus t. -/
theorem rotate (t : ℕ) (ht : t ≤ m+4) (x : Fin (m+4)) :
    (run (cycle m) (List.replicate t false) x).val =
    if t ≤ x.val then x.val - t else x.val + m + 4 - t := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ,run_cons,ih (by omega)]
    simp only [cycle]
    split_ifs <;> omega

def step (m : ℕ) := List.replicate (m+3) false ++ [true]

theorem advance (x : Fin (m+4)) :
    (run (cycle m) (step m) x).val =
    if x.val = 0 ∨ x.val = m+3 then 0 else x.val+1 := by
  rw [step,run_append,run_cons,run_nil]
  simp only [cycle]
  rw [rotate _ (by omega)]
  split_ifs <;> omega

def repeatStep (m : ℕ) : ℕ → List Bool
  | 0 => []
  | t+1 => step m ++ repeatStep m t

theorem arrive (t : ℕ) (x : Fin (m+4)) (h : x.val = 0 ∨ m+4 ≤ x.val+t) :
    (run (cycle m) (repeatStep m t) x).val = 0 := by
  induction t generalizing x with
  | zero => simp only [repeatStep,run_nil]; omega
  | succ t ih =>
    rw [repeatStep,run_append]
    apply ih
    rw [advance]
    split <;> omega

theorem resets (m : ℕ) :
    ∃ w, move (cycle m) univ w = ({⟨0,by omega⟩} : Finset (Fin (m+4))) := by
  refine ⟨repeatStep m (m+3),?_⟩
  ext y
  simp only [move, mem_image, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨x,rfl⟩
    exact Fin.ext (arrive _ x (by omega))
  · rintro rfl
    exact ⟨⟨0,by omega⟩, Fin.ext (arrive _ _ (Or.inl rfl))⟩

/-- Two states are distinct and do not form an edge of 0--1--...--t. -/
def Far (t : ℕ) (x y : Fin (m+4)) : Prop :=
  x.val ≠ y.val ∧ (x.val < t → y.val ≠ x.val+1) ∧ (y.val < t → x.val ≠ y.val+1)

theorem next_far (x y : Fin (m+4)) (a : Bool) (t : ℕ) (small : t ≤ 2)
    (p : Far (t+1) x y) : Far t (cycle m a x) (cycle m a y) := by
  cases a <;> simp only [Far,cycle] at * <;> split_ifs <;> omega

theorem no_meeting (x y : Fin (m+4)) (w : List Bool) (len : w.length ≤ 3)
    (p : Far w.length x y) : run (cycle m) w x ≠ run (cycle m) w y := by
  induction w generalizing x y with
  | nil => exact fun h ↦ p.1 (congrArg Fin.val h)
  | cons a w ih =>
    rw [List.length_cons] at len p
    exact ih _ _ (by omega) (next_far x y a _ (by omega) p)



/-- Every row avoiding the three path edges has finite cost at least four. -/
theorem path_slow {S : Finset (Fin (m+4))} (k : ℕ) (hk : 2 ≤ k)
    (a b c d : Fin (m+4)) (ha : a.val = 0) (hb : b.val = 1)
    (hc : c.val = 2) (hd : d.val = 3)
    (mem : S ∈ free k {a,b} {b,c} {c,d}) : S ∈ late (cycle m) k 4 := by
  obtain ⟨sz,ab,bc,cd⟩ := mem_free.mp mem
  refine mem_late.mpr ⟨sz,?_⟩
  obtain ⟨v,sync⟩ := resets m
  have low := card_le_card (image_mono (run (cycle m) v) (subset_univ S))
  change (move (cycle m) S v).card ≤ (move (cycle m) univ v).card at low
  rw [sync,card_singleton] at low
  obtain ⟨w,p,eq⟩ := short_exists (show ∃ z, (move (cycle m) S z).card < S.card from
    ⟨v,by omega⟩)
  rw [← eq]
  by_contra! early
  have miss (x y : Fin (m+4)) (hx : x ∈ S) (hy : y ∈ S) (small : x.val < w.length) :
      y.val ≠ x.val + 1 := by
    intro edge
    have u : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
    rcases u with x0 | x1 | x2
    · exact ab (pair_inside ((show x = a by omega) ▸ hx) ((show y = b by omega) ▸ hy))
    · exact bc (pair_inside ((show x = b by omega) ▸ hx) ((show y = c by omega) ▸ hy))
    · exact cd (pair_inside ((show x = c by omega) ▸ hx) ((show y = d by omega) ▸ hy))
  apply p.loss.ne
  apply card_image_of_injOn
  intro x hx y hy e
  by_contra dif
  exact no_meeting x y w (by omega)
    ⟨fun h ↦ dif (Fin.ext h),miss x y hx hy,miss y x hy hx⟩ e

/-- Equality for every n ≥ 4 and 2 ≤ k ≤ n, on a binary synchronizing example. -/
theorem four_exact (m k : ℕ) (hk : 2 ≤ k) (small : k ≤ m+4) :
    (late (cycle m) k 4).card = bound (m+4) k := by
  let a : Fin (m+4) := ⟨0,by omega⟩
  let b : Fin (m+4) := ⟨1,by omega⟩
  let c : Fin (m+4) := ⟨2,by omega⟩
  let d : Fin (m+4) := ⟨3,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  have ac : a ≠ c := by simp [a,c]
  have ad : a ≠ d := by simp [a,d]
  have bc : b ≠ c := by simp [b,c]
  have bd : b ≠ d := by simp [b,d]
  have cd : c ≠ d := by simp [c,d]
  have n : k ≤ Fintype.card (Fin (m+4)) := by simpa using small
  have eq : (free k {a,b} {b,c} {c,d}).card = bound (m+4) k := by
    have x : ({a,b} ∪ {b,c} : Finset _) = {a,b,c} := by
      ext; simp only [mem_union,mem_insert,mem_singleton]; tauto
    have y : ({a,b} ∪ {c,d} : Finset _) = {a,b,c,d} := by
      ext; simp only [mem_union,mem_insert,mem_singleton]; tauto
    have z : ({b,c} ∪ {c,d} : Finset _) = {b,c,d} := by
      ext; simp only [mem_union,mem_insert,mem_singleton]; tauto
    have u : ({a,b} ∪ {b,c} ∪ {c,d} : Finset _) = {a,b,c,d} := by
      ext; simp only [mem_union,mem_insert,mem_singleton]; tauto
    rw [free_path n (card_pair ab) (card_pair bc) (card_pair cd),Fintype.card_fin]
    · rw [x]; simp [ab,ac,bc]
    · rw [y]; simp [ab,ac,ad,bc,bd,cd]
    · rw [z]; simp [bc,bd,cd]
    · rw [u]; simp [ab,ac,ad,bc,bd,cd]
  apply le_antisymm
  · simpa using four_upper (cycle m) n
  · rw [← eq]
    exact card_le_card (fun _ h ↦ path_slow k hk a b c d rfl rfl rfl rfl h)

#print axioms four_exact
end Cerny204.ThreeSteps
