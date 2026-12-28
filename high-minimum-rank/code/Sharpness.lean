/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import CycleFold

/-!
# Sharp local cost and exact minimum-rank length for all positive r
-/
@[expose] public section
noncomputable section
namespace Cerny175.Example

open Finset Cerny104 Cerny105 Cerny110
open scoped Classical

variable {r : ℕ} (hr : 0 < r)

def parallelClass (r i j : ℕ) : Prop :=
  i = j ∨ i = j+r ∨ j = i+r ∨ i = j+2*r ∨ j = i+2*r

theorem reflect_step (x y : State r) (a : Bool)
    (h : parallelClass r (step hr a x).val (step hr a y).val) :
    parallelClass r x.val y.val := by
  have bx := x.isLt
  have by' := y.isLt
  unfold parallelClass at *
  cases a
  · rw [rotate_val,rotate_val] at h
    split_ifs at h <;> try omega
    all_goals simp only [false_or] at h; omega
  · rw [fold_val,fold_val] at h
    split_ifs at h <;> omega

theorem reflect_merge (x y : State r) (w : List Bool)
    (h : run (step hr) w x = run (step hr) w y) :
    parallelClass r x.val y.val := by
  induction w generalizing x y with
  | nil => exact Or.inl (congrArg Fin.val h)
  | cons a w ih => exact reflect_step hr _ _ a (ih _ _ h)

theorem rank_lower (w : List Bool) : r ≤ (out (step hr) w).card := by
  apply band_lower hr (by omega)
  intro x y _ _ _ _ eq
  have h := reflect_merge hr x y w eq
  unfold parallelClass at h
  apply Fin.ext
  omega

theorem finish_size : (out (step hr) (finish r)).card = r :=
  (finish_upper hr).antisymm (rank_lower hr _)

theorem minimum : Least (step hr) (finish r) := by
  intro w
  rw [finish_size]
  exact rank_lower hr w

def time (w : List Bool) : ℕ := w.count false

theorem time_rot (w : List Bool) : time (w++[false]) = time w+1 := by
  simp [time, List.count_append]

theorem time_fold (w : List Bool) : time (w++[true]) = time w := by
  simp [time,List.count_append]

theorem time_le (w : List Bool) : time w ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => exact le_refl _
  | append_singleton w a ih =>
    rw [List.length_append]
    cases a <;> simp only [time_rot,time_fold,List.length_singleton] <;> omega

/-- Until x+t reaches 4r, a trajectory can have crossed zero at most once.
At that crossing it may receive a single extra displacement of r. -/
theorem track (x : State r) (pos : 0 < x.val) (w : List Bool)
    (short : x.val+time w < 4*r) :
    let d := x.val+time w
    let y := (run (step hr) w x).val
    (d < 3*r ∧ y = d) ∨ (3*r ≤ d ∧ (y+3*r = d ∨ y+2*r = d)) := by
  dsimp only
  induction w using List.reverseRecOn with
  | nil => exact Or.inl ⟨x.isLt,rfl⟩
  | append_singleton w a ih =>
    rw [run_cat,Function.comp_apply]
    cases a
    · rw [time_rot] at short ⊢
      have before := ih (by omega)
      change ( _ ∧ (step hr false _).val = _ ) ∨
        (_ ∧ ((step hr false _).val + _ = _ ∨ (step hr false _).val + _ = _))
      rw [rotate_val]
      split_ifs <;> omega
    · rw [time_fold] at short ⊢
      have before := ih short
      change ( _ ∧ (step hr true _).val = _ ) ∨
        (_ ∧ ((step hr true _).val + _ = _ ∨ (step hr true _).val + _ = _))
      rw [fold_val]
      split_ifs <;> omega

theorem early_injective (x y : State r)
    (px : 1 ≤ x.val) (sx : x.val ≤ 2*r) (py : 1 ≤ y.val) (sy : y.val ≤ 2*r)
    (w : List Bool) (short : time w < 2*r)
    (eq : run (step hr) w x = run (step hr) w y) : x = y := by
  have a := track hr x px w (by omega)
  have b := track hr y py w (by omega)
  dsimp only at a b
  rw [eq] at a
  apply Fin.ext
  omega

theorem first_lower (w : List Bool) (short : w.length ≤ 2*r) :
    (out (step hr) (pre r ++ w)).card = 2*r := by
  have inj : Set.InjOn (run (step hr) w) ↑(out (step hr) (pre r)) := by
    intro x hx y hy eq
    have bx : 1 ≤ x.val ∧ x.val ≤ 2*r := by
      obtain ⟨u,_,rfl⟩ := mem_go.mp hx
      exact ⟨(pre_value hr u).1,(pre_value hr u).2.1⟩
    have by' : 1 ≤ y.val ∧ y.val ≤ 2*r := by
      obtain ⟨u,_,rfl⟩ := mem_go.mp hy
      exact ⟨(pre_value hr u).1,(pre_value hr u).2.1⟩
    cases w using List.reverseRecOn with
    | nil => exact eq
    | append_singleton v a =>
      simp only [List.length_append,List.length_singleton] at short
      have h := time_le v
      cases a
      · rw [run_cat,Function.comp_apply,Function.comp_apply] at eq
        exact early_injective hr x y bx.1 bx.2 by'.1 by'.2 v (by omega) (rotate_injective hr eq)
      · exact early_injective hr x y bx.1 bx.2 by'.1 by'.2 _ (by rw [time_fold]; omega) eq
  rw [out_append,go,card_image_iff.mpr inj,pre_size]

theorem long_enough (w : List Bool) (goal : (out (step hr) w).card = r) :
    3*r-1 ≤ time w := by
  by_contra! short
  have big : r+1 ≤ (out (step hr) w).card := by
    apply band_lower hr (by omega)
    intro x y x1 x2 y1 y2 eq
    have same := reflect_merge hr x y w eq
    unfold parallelClass at same
    have a := track hr x x1 w (by omega)
    have b := track hr y y1 w (by omega)
    dsimp only at a b
    rw [eq] at a
    apply Fin.ext
    omega
  omega

/-- Each fold can eliminate at most one point. -/
theorem fold_cost (S : Finset (State r)) :
    S.card ≤ (S.image (step hr true)).card+1 := by
  let z : State r := ⟨0,by omega⟩
  have inc : S.erase z ⊆ S.image (step hr true) := by
    intro x hx
    obtain ⟨diff,mem⟩ := mem_erase.mp hx
    have nz : x.val ≠ 0 := fun eq => diff (Fin.ext eq)
    exact mem_image.mpr ⟨x,mem,by simp [step,nz]⟩
  have cs := card_le_card inc
  by_cases e : z ∈ S
  · rw [card_erase_of_mem e] at cs
    omega
  · rw [erase_eq_of_notMem e] at cs
    omega

theorem count_cost (w : List Bool) :
    3*r + time w ≤ (out (step hr) w).card+w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [time,out,State]
  | append_singleton w a ih =>
    rw [List.length_append,List.length_singleton,out_append,go_one]
    cases a
    · rw [time_rot,card_image_of_injective _ (rotate_injective hr)]
      omega
    · rw [time_fold]
      have h := fold_cost hr (out (step hr) w)
      omega

theorem global_lower (w : List Bool) (hw : (out (step hr) w).card = r) :
    5*r-1 ≤ w.length := by
  have := long_enough hr w hw
  have := count_cost hr w
  omega

include hr in
theorem sharp :
    ∃ (δ : Bool → Fin (3*r) → Fin (3*r)) (p z : List Bool),
      TransitiveAction δ ∧ Least δ z ∧ (out δ z).card = r ∧ z.length = 5*r-1 ∧
      (∀ w, (out δ w).card = r → 5*r-1 ≤ w.length) ∧
      (out δ p).card = 2*r ∧
      (∀ u : List Bool, u.length ≤ 2*r → (out δ (p++u)).card = 2*r) ∧
      ∃ u : List Bool, u.length = 2*r+1 ∧ (out δ (p++u)).card < 2*r := by
  refine ⟨step hr, pre r, finish r, connected hr, minimum hr, finish_size hr, finish_length hr,
    global_lower hr, pre_size hr, first_lower hr, ?_⟩
  have hi : Fintype.card (State r) ≤ 3 * (out (step hr) (finish r)).card := by
    simp [State, finish_size hr]
  have nonmin : (out (step hr) (finish r)).card < (out (step hr) (pre r)).card := by
    rw [finish_size,pre_size]
    omega
  obtain ⟨u,h,c⟩ := third_prefix (connected hr) (minimum hr) hi nonmin
  rw [pre_size,show Fintype.card (State r) = 3*r by simp [State]] at h
  rw [pre_size] at c
  have low : 2*r < u.length := by
    by_contra! small
    exact c.ne (first_lower hr u small)
  exact ⟨u,by omega,c⟩

end Cerny175.Example
