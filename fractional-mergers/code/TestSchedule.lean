/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import BinaryCover

/-!
# Following the unabsorbed trajectories against an arbitrary binary word
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

variable {V : Type*} {d L : ℕ} [NeZero L] (m : Selector V d)

/-- The schedule is computed without absorption. At each test we record
the bijection sending every initial position to its tested address. -/
def schedule (i : Fin L) : List Bool → List (V → V)
  | [] => []
  | b :: w =>
    let rest := (schedule (level i b) w).map (fun f ↦ f ∘ m.move b)
    if due i b then m.move b :: rest else rest

theorem schedule_perm (w : List Bool) (i : Fin L) :
    ∀ f ∈ schedule m i w, Function.Bijective f := by
  induction w generalizing i with
  | nil => simp [schedule]
  | cons b w ih =>
    intro f hf
    simp only [schedule] at hf
    split at hf
    · rcases List.mem_cons.mp hf with rfl|h
      · exact m.perm b
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
      exact (ih _ _ hg).comp (m.perm b)
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact (ih _ _ hg).comp (m.perm b)

theorem schedule_cost (w : List Bool) (i : Fin L) :
    (schedule m i w).length * L ≤ i.val+w.length := by
  induction w generalizing i with
  | nil => simp [schedule]
  | cons b w ih =>
    have tail := ih (level i b)
    simp only [schedule,List.length_cons]
    split
    next yes =>
      have e : i.val+1 = L := yes.2
      have z : level i b = 0 := by simp [level,yes.1,e]
      rw [z,Fin.val_zero] at tail
      rw [List.length_cons,List.length_map,Nat.succ_mul,z]
      omega
    rw [List.length_map]
    have lim : (level i b).val ≤ i.val+1 := by
      unfold level
      split
      · simp
      split <;> simp
    omega

theorem stays_main [DecidableEq V] {B : ℕ} [NeZero B] (A : Finset V) (o : V)
    (w : List Bool) (x : V) (i : Fin L) (miss : ∀ f ∈ schedule m i w, f x ∉ A) :
    ∃ j, run (machine (B:=B) m A o) w (main x i) = main (run m.move w x) j := by
  induction w generalizing x i with
  | nil => exact ⟨i,rfl⟩
  | cons b w ih =>
    simp only [schedule] at miss
    have away : ¬ (due i b ∧ m.move b x ∈ A) := by
      rintro ⟨h,e⟩
      rw [ite_eq_left h] at miss
      exact miss _ List.mem_cons_self e
    rw [run_cons,main_step,ite_eq_right away]
    apply ih
    intro f hf
    have mem := List.mem_map_of_mem (f:=fun g : V → V ↦ g ∘ m.move b) hf
    split at miss
    · exact miss _ (List.mem_cons_of_mem _ mem)
    exact miss _ mem

theorem reset_hits [DecidableEq V] {B : ℕ} [NeZero B] (A : Finset V) (o : V)
    [Fintype V] (w : List Bool) (reset : (out (machine (L:=L) (B:=B) m A o) w).card = 1)
    :
    ∃ x₀ : V, ∀ x : V, x ≠ x₀ → ∃ f ∈ schedule m (0:Fin L) w, f x ∈ A := by
  by_cases all : ∀ x, ∃ f ∈ schedule m (0:Fin L) w, f x ∈ A
  · exact ⟨o,fun x _ ↦ all x⟩
  push Not at all
  obtain ⟨x,hx⟩ := all
  refine ⟨x,?_⟩
  intro y ne
  by_contra! hy
  obtain ⟨i,hi⟩ := stays_main (B:=B) m A o w x _ hx
  obtain ⟨j,hj⟩ := stays_main (B:=B) m A o w y _ hy
  obtain ⟨z,hz⟩ := card_eq_one.mp reset
  have single (a : Space V L B) : run (machine m A o) w a = z := by
    have hit : run (machine m A o) w a ∈ out (machine m A o) w := run_mem (mem_univ _) ..
    rwa [hz,mem_singleton] at hit
  rw [single] at hi hj
  have e := hj.symm.trans hi
  exact ne ((running_perm m w).1 (congrArg Prod.fst (Sum.inl.inj e)))

#print axioms reset_hits

end Binary
end Cerny195
