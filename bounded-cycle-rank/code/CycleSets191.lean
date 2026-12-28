/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwoClass191
public import Rotation191
public import Cyclic177

/-!
# Cycle count by distinct periodic orbits of the induced transformation
-/

@[expose] public section

noncomputable section

namespace Cerny191.Two

open Function Finset Cerny104 Cerny105 Cerny110
open scoped Classical

open Cerny177.Short

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S : Finset Q} {u v w z a p : List A} {K L b l n : ℕ} {α β h e : ℝ}

/-- A periodic point contributes its actual orbit, in particular not its period length alone. -/
def loopSet (g : Q → Q) (x : Q) : Finset Q :=
  (range (minimalPeriod g x)).image (fun i => g^[i] x)

/-- Count equal cycles once, including distinct cycles of the same length. -/
def circuits (g : Q → Q) : Finset (Finset Q) :=
  (univ.filter (fun x => x ∈ periodicPts g)).image (loopSet g)

def physical (b : ℕ) : ClassTest.{uQ,uA} :=
  fun _ A _ _ δ _ => ∃ a : List A, a.length ≤ b ∧ (circuits (run δ a)).card ≤ 2

variable {g : Q → Q} {x y : Q}

omit [Fintype Q] [DecidableEq Q] in
theorem rep_run (δ : A → Q → Q) (a : List A) (i : ℕ) (x : Q) :
    run δ (rep a i) x = (run δ a)^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    change run δ (a ++ rep a i) x = _
    rw [run_cat,comp_apply,ih,iterate_succ_apply]

omit [Fintype Q] in
theorem loop_size (g : Q → Q) (x : Q) :
    (loopSet g x).card = minimalPeriod g x := by
  unfold loopSet
  rw [card_image_iff.mpr ?_,card_range]
  intro i hi j hj eq
  exact iterate_injOn_Iio_minimalPeriod (mem_range.mp hi) (mem_range.mp hj) eq

omit [Fintype Q] in
theorem loop_contains (hx : x ∈ periodicPts g) (j : ℕ) : g^[j] x ∈ loopSet g x :=
  mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt j (minimalPeriod_pos_of_mem_periodicPts hx)),
    (isPeriodicPt_minimalPeriod g x).iterate_mod_apply j⟩

omit [Fintype Q] in
theorem loop_cycle (hx : x ∈ periodicPts (run δ a)) :
    Cycle δ a (loopSet (run δ a) x) := by
  let g := run δ a
  let m := minimalPeriod g x
  have hm : 0 < m := minimalPeriod_pos_of_mem_periodicPts hx
  have fix : g^[m] x = x := isPeriodicPt_minimalPeriod g x
  refine ⟨⟨x,loop_contains hx 0⟩,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    simpa only [iterate_succ_apply'] using loop_contains hx (i+1)
  intro y hy z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  have low : i < m := mem_range.mp hi
  let q := j+(m-i)
  refine ⟨q%m,by rw [loop_size]; exact Nat.mod_lt q hm,?_⟩
  rw [rep_run]
  change g^[q%m] (g^[i] x) = g^[j] x
  rw [((isPeriodicPt_minimalPeriod g x).apply_iterate i).iterate_mod_apply q,
    ← iterate_add_apply,show q+i=j+m by unfold q; omega,iterate_add_apply,fix]

end Cerny191.Two
