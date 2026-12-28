/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cycles191

/-!
# Marginally uniform rotations of two arbitrary cycles
-/

@[expose] public section

noncomputable section

namespace Cerny191.Two

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z a : List A} {L n k t i j : ℕ} {α β h e b : ℝ}
    {x y : Q}

@[simp] theorem rep_length (a : List A) (i : ℕ) :
    (rep a i).length = i * a.length := by
  induction i with
  | zero => simp [rep]
  | succ i ih =>
    change (a ++ rep a i).length = _
    rw [List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem rep_add (a : List A) (i j : ℕ) : rep a (i+j) = rep a i ++ rep a j := by
  simp only [rep, List.replicate_add, List.flatten_append]

omit [Fintype Q] [DecidableEq Q] in
theorem Stable.cat (p : Stable δ S u) (q : Stable δ S v) : Stable δ S (u ++ v) := by
  intro x hx
  rw [run_cat, Function.comp_apply]
  exact q _ (p _ hx)

namespace Cycle

omit [Fintype Q] [DecidableEq Q] in
theorem stable (h : Cycle δ a S) (i : ℕ) : Stable δ S (rep a i) := by
  induction i with
  | zero => exact fun _ hx ↦ hx
  | succ i ih => exact h.stay.cat ih

omit [Fintype Q] [DecidableEq Q] in
theorem sum {R : Type*} [AddCommMonoid R] (h : Cycle δ a S) (hx : x ∈ S) (f : Q → R) :
    ∑ i ∈ range S.card, f (run δ (rep a i) x) = ∑ y ∈ S, f y := by
  let g := fun i ↦ run δ (rep a i) x
  have eq : (range S.card).image g = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact h.stable i _ hx
    · intro hy
      obtain ⟨i, hi, e⟩ := h.reach x hx y hy
      exact mem_image.mpr ⟨i, mem_range.mpr hi, e⟩
  have inj : Set.InjOn g ↑(range S.card) := card_image_iff.mp (by rw [eq, card_range])
  calc
    _ = ∑ y ∈ (range S.card).image g, f y := (sum_image inj).symm
    _ = _ := by rw [eq]

omit [Fintype Q] [DecidableEq Q] in
theorem shift {R : Type*} [AddCommMonoid R] (h : Cycle δ a S) (i : ℕ) (f : Q → R) :
    ∑ y ∈ S, f (run δ (rep a i) y) = ∑ y ∈ S, f y := by
  obtain ⟨z, hz⟩ := h.live
  rw [← h.sum hz (fun y ↦ f (run δ (rep a i) y)), ← h.sum (h.stable i _ hz) f]
  apply sum_congr rfl
  intro j _
  have eq : run δ (rep a j ++ rep a i) z = run δ (rep a i ++ rep a j) z := by
    rw [← rep_add, ← rep_add, Nat.add_comm j i]
  rw [run_cat, run_cat, Function.comp_apply, Function.comp_apply] at eq
  exact congrArg f eq

omit [Fintype Q] [DecidableEq Q] in
theorem left_sum {R : Type*} [Semiring R] (h : Cycle δ a S) (hx : x ∈ S)
    (d : ℕ) (f : Q → R) :
    ∑ i ∈ range S.card, ∑ j ∈ range d, f (run δ (rep a (i+j)) x) =
      (d:R) * ∑ y ∈ S, f y := by
  rw [sum_comm]
  simp only [show ∀ i j, rep a (i+j) = rep a j ++ rep a i from
    fun i j ↦ by rw [Nat.add_comm, rep_add], run_cat, Function.comp_apply,
    h.sum (h.stable _ _ hx) f, sum_const, card_range, nsmul_eq_mul]

omit [Fintype Q] [DecidableEq Q] in
theorem right_sum {R : Type*} [Semiring R] (h : Cycle δ a S) (hx : x ∈ S)
    (c : ℕ) (f : Q → R) :
    ∑ i ∈ range c, ∑ j ∈ range S.card, f (run δ (rep a (i+j)) x) =
      (c:R) * ∑ y ∈ S, f y := by
  simp only [rep_add, run_cat, Function.comp_apply, h.sum (h.stable _ _ hx) f,
    sum_const, card_range, nsmul_eq_mul]

end Cycle

end Cerny191.Two
