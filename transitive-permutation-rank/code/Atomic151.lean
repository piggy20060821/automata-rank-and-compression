/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import NoJoint151

/-!
# Every real test supported in a short fibre is constant on the fibre
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


variable {z₀ : Q}

theorem Setup.factor (s : Setup δ S v z₀ N T D) (safe : Locked δ S (D+v.length))
    (m : g ∈ zone δ S) (w u : List A) (c : w.length+u.length ≤ D+v.length)
    (supp : ∀ x, g x ≠ 0 → run δ u (run δ w x) = z₀) :
    Function.FactorsThrough g (run δ w) := by
  induction w using List.reverseRecOn generalizing u with
  | nil =>
    intro i j h
    exact congrArg g h
  | append_singleton w a ih =>
    rw [List.length_append,List.length_singleton] at c
    have const := ih (a::u) (by rw [List.length_cons];omega)
      (fun x h ↦ by simpa only [run_cat,Function.comp_apply,run_cons,run_nil] using supp x h)
    let F := Function.extend (run δ w) g 0
    have eq : F ∘ run δ w = g := const.extend_comp (0 : Q → ℝ)
    have j := s.priced
    have orig := (s.win.whole w (by omega)).lift
    obtain ⟨f,d,t⟩ := orig (f:=F) (by rwa [eq])
    have r (i : Q) : f (run δ w i) = g i :=
      (t _ (in_range.mpr ⟨i,rfl⟩)).trans (congrFun eq i)
    have test (y : Q) (h : y ∈ out δ w) (l : f y ≠ 0) : run δ u (δ a y) = z₀ := by
      obtain ⟨i,rfl⟩ := in_range.mp h
      rw [r] at l
      simpa only [run_cat,Function.comp_apply,run_cons,run_nil] using supp i l
    intro i k he
    by_cases b : run δ w i = run δ w k
    · exact const b
    simp only [run_cat,Function.comp_apply,run_cons,run_nil] at he
    obtain ⟨p,q,t⟩ := s.win.fold b he
    have paired := (s.win.whole (w++[a]) (by simp;omega)).both
    have mi : run δ w i ∈ out δ w := in_range.mpr ⟨_,rfl⟩
    have mk : run δ w k ∈ out δ w := in_range.mpr ⟨_,rfl⟩
    rw [← r i,← r k]
    exact constant_step safe t d u (by omega) test mi mk
      (paired rfl t mi mk) (paired rfl t.swap mk mi)

/-- One-dimensionality of the subspace supported on an affordable fibre. -/
theorem Setup.atomic (s : Setup δ S v z₀ N T D) (safe : Locked δ S (D+v.length))
    (m : f ∈ zone δ S) (c : Seen δ S D C) (supp : ∀ i, f i ≠ 0 → i ∈ C)
    (i : x ∈ C) (j : y ∈ C) : f x = f y := by
  obtain ⟨u,l,rfl⟩ := c
  have fac := s.factor safe m (u++v) [] (by simp;omega)
    (fun t h ↦ s.col.inv u t (supp t h))
  exact fac ((s.col.inv u _ i).trans (s.col.inv u _ j).symm)

#print axioms Setup.atomic

end Cerny151
