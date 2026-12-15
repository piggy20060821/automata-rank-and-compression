/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import OddTable104

/-!
# Simplicity and strong connectivity of the three-point construction
-/

@[expose] public section

noncomputable section

namespace Cerny104

namespace OddTable

variable {d : ℕ} [NeZero d]

def concentrate (i : Fin d) : List Bool := List.replicate (-i).val false ++ [true]

theorem concentrate_run (i : Fin d) (x : Q d) :
    run (δ d) (concentrate i) x = point (1 : Fin d) (tag i x+1) := by
  rw [concentrate,run_cat,Function.comp_apply,rot_reach]
  exact fold_focus i x

theorem next (c : Fin 3) :
    run (δ d) (concentrate (1 : Fin d)) (point 1 c) = point 1 (c+1) := by
  rw [concentrate_run,point_tag]

private theorem around (c z : Fin 3) : z=c ∨ z=c+1 ∨ z=c+1+1 := by
  revert c z
  decide

theorem circuit (d : ℕ) [NeZero d] (c z : Fin 3) :
    ∃ w, run (δ d) w (point (1 : Fin d) c) = point 1 z := by
  rcases around c z with rfl|rfl|rfl
  · exact ⟨[],rfl⟩
  · exact ⟨_,next c⟩
  exact ⟨concentrate (1 : Fin d) ++ concentrate (1 : Fin d),
    by rw [run_cat,Function.comp_apply,next,next]⟩

theorem represent (x : Q d) : ∃ i : Fin d, ∃ c : Fin 3, x = point i c := by
  rcases x with _|⟨i,c⟩
  · exact ⟨0,0,rfl⟩
  cases c
  · exact ⟨i,1,rfl⟩
  exact ⟨i,2,rfl⟩

theorem connected (hd : 2 ≤ d) (x y : Q d) : ∃ w, run (δ d) w x = y := by
  obtain ⟨i,c,rfl⟩ := represent y
  obtain ⟨v,p⟩ := circuit d 1 c
  refine ⟨[true,true] ++ (v ++ List.replicate (i-1).val false),?_⟩
  rw [run_cat,Function.comp_apply,reset hd,run_cat,Function.comp_apply,p,rot_reach,point_move]

private theorem triangle {s : Fin 3 → Fin 3 → Prop} (q : Equivalence s)
    (step : ∀ i j, s i j → s (i+1) (j+1)) {x y} (n : x ≠ y) (p : s x y) :
    ∀ i j, s i j := by
  have dir : ∀ i j : Fin 3, i ≠ j → j=i+1 ∨ i=j+1 := by decide
  have z : ∃ u, s u (u+1) := by
    rcases dir x y n with b|b
    · subst y; exact ⟨x,p⟩
    subst x; exact ⟨y,q.symm p⟩
  obtain ⟨u,h⟩ := z
  have forward (i) : s i (i+1) := by
    rcases around u i with rfl|rfl|rfl
    · exact h
    · exact step _ _ h
    exact step _ _ (step _ _ h)
  intro i j
  rcases around i j with rfl|rfl|rfl
  · exact q.refl _
  · exact forward i
  exact q.trans (forward i) (forward (i+1))

theorem simple (d : ℕ) [NeZero d] : Simple (δ d) := by
  rintro s eq letters ⟨x,y,ne,hxy⟩ u v
  have cl (w : List Bool) (p q) (h : s p q) : s (run (δ d) w p) (run (δ d) w q) := by
    induction w generalizing p q with
    | nil => exact h
    | cons a w ih => exact ih _ _ (letters a _ _ h)
  have sp : ∃ i, tag i x ≠ tag i y := by
    by_contra! no
    exact ne (tags_separate no)
  obtain ⟨i,sep⟩ := sp
  have pair := cl (concentrate i) x y hxy
  rw [concentrate_run,concentrate_run] at pair
  let t := fun a b ↦ s (point (1 : Fin d) a) (point 1 b)
  have tq : Equivalence t :=
    ⟨fun _ ↦ eq.refl _, fun e ↦ eq.symm e,fun e b ↦ eq.trans e b⟩
  have ts (j k) (h : t j k) : t (j+1) (k+1) := by
    have z := cl (concentrate (1 : Fin d)) _ _ h
    rwa [next,next] at z
  have all := triangle tq ts (show tag i x + 1 ≠ tag i y + 1 from
    fun e ↦ sep (add_right_cancel e)) pair
  have centre (z : Q d) : s z none := by
    obtain ⟨j,c,rfl⟩ := represent z
    have a := cl (List.replicate (j-1).val false) _ _ (all c 0)
    rw [rot_reach,rot_reach,point_move,point_move] at a
    exact a
  exact eq.trans (centre u) (eq.symm (centre v))

end OddTable

end Cerny104
