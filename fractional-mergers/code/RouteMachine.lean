/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import DelayMachine

/-!
# Strong connectivity at every admissible order
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

variable {V : Type*} [DecidableEq V] {d L B : ℕ}
  [NeZero L] [NeZero B] (m : Selector V d) (A : Finset V) (o : V)

omit [DecidableEq V] in
theorem running_perm (w : List Bool) : Function.Bijective (run m.move w) := by
  induction w with
  | nil => exact Function.bijective_id
  | cons a w ih => exact ih.comp (m.perm a)

theorem helper_walk (j : ℕ) (hj : j < B) :
    run (machine (L:=L) (B:=B) m A o) (List.replicate j true) (help 0) =
      help ⟨j,hj⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ',run_cat,Function.comp_apply,ih (by omega),run_cons,run_nil,help_step]
    simp [hj]

theorem exit_path :
    ∃ w, run (machine (L:=L) (B:=B) m A o) w (help 0) = main o 0 := by
  have lt : B-1 < B := Nat.sub_lt (NeZero.pos B) (by decide)
  refine ⟨List.replicate (B-1) true ++ [true],?_⟩
  rw [run_cat,Function.comp_apply,helper_walk m A o _ lt,run_cons,run_nil,help_step]
  simp [Nat.sub_add_cancel (NeZero.pos B)]

/-- A seed between two restarts routes an arbitrary counter state into level zero. -/
theorem route (dl : d < L) (x : V) (i : Fin L) (y : V) :
    ∃ w, run (machine (B:=B) m A o) w (main x i) = main y 0 := by
  obtain ⟨z,hz⟩ := (m.perm true).2 y
  obtain ⟨u,hu⟩ := (m.row (m.move true x)).2 z
  change run m.move (m.seed u) (m.move true x) = z at hu
  obtain ⟨j,hj⟩ := no_test (B:=B) m A o (m.seed u) (m.move true x) (0:Fin L)
    (by simp [m.size,dl])
  refine ⟨true :: (m.seed u ++ [true]),?_⟩
  rw [run_cons,restart,run_cat,Function.comp_apply,hj,run_cons,run_nil,restart,hu,hz]

theorem to_help (dl : d < L) (hn : A.Nonempty) (s : Space V L B) :
    ∃ w, run (machine m A o) w s = help 0 := by
  rcases s with ⟨x,i⟩ | j
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨z,hz⟩ := (running_perm m (List.replicate L false)).2 y
    obtain ⟨w,hw⟩ := route (B:=B) m A o dl x i z
    refine ⟨w ++ List.replicate L false,?_⟩
    change run (machine m A o) _ (main x i) = _
    rw [run_cat,Function.comp_apply,hw,tested]
    simp [hz,hy]
  exact ⟨[false],rfl⟩

theorem from_help (dl : d < L) (s : Space V L B) :
    ∃ w, run (machine m A o) w (help 0) = s := by
  rcases s with ⟨x,i⟩ | j
  · obtain ⟨y,hy⟩ := (running_perm m (List.replicate i.val false)).2 x
    obtain ⟨v,hv⟩ := exit_path (L:=L) (B:=B) m A o
    obtain ⟨w,hw⟩ := route (B:=B) m A o dl o 0 y
    refine ⟨v ++ (w ++ List.replicate i.val false),?_⟩
    rw [run_cat,Function.comp_apply,hv,run_cat,Function.comp_apply,hw,climb m A o y _ i.isLt,hy]
    rfl
  exact ⟨_,helper_walk m A o j.val j.isLt⟩

def Strong {X : Type*} (δ : Bool → X → X) :=
  ∀ x y, ∃ w, run δ w x = y

theorem connected (dl : d < L) (hn : A.Nonempty) :
    Strong (machine (L:=L) (B:=B) m A o) := by
  intro x y
  obtain ⟨u,hu⟩ := to_help m A o dl hn x
  obtain ⟨v,hv⟩ := from_help m A o dl y
  exact ⟨u++v,by rw [run_cat,Function.comp_apply,hu,hv]⟩

#print axioms connected

end Binary
end Cerny195
