/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Ceiling128

/-!
# Short detectable motion in the space of differences
-/

@[expose] public section

noncomputable section

namespace Cerny128

open Finset Cerny104 Cerny105 Cerny106 Cerny123 Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {u v w : List A} {p : Q → ℝ} {K : ℝ}
    {H J S : Finset Q} {r i j h d k n : ℕ}

def diff (δ : A → Q → Q) (p : Q → ℝ) (w : List A) := act δ w p - p

def cloud (δ : A → Q → Q) (p : Q → ℝ) :=
  Submodule.span ℝ (Set.range (diff δ p))

def depth (δ : A → Q → Q) (p : Q → ℝ) := finrank ℝ (cloud δ p)

def layer (δ : A → Q → Q) (p : Q → ℝ) (i : ℕ) :=
  Submodule.span ℝ {d | ∃ w : List A, w.length ≤ i ∧ diff δ p w = d}

theorem belongs (δ : A → Q → Q) (p : Q → ℝ) (hw : w.length ≤ i) :
    diff δ p w ∈ layer δ p i := Submodule.subset_span ⟨w,hw,rfl⟩

theorem member (δ : A → Q → Q) (p : Q → ℝ) (w : List A) :
    diff δ p w ∈ cloud δ p := Submodule.subset_span ⟨w,rfl⟩

theorem inside (δ : A → Q → Q) (p : Q → ℝ) (i : ℕ) : layer δ p i ≤ cloud δ p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,_,rfl⟩
  exact member δ p u

theorem along (δ : A → Q → Q) (p : Q → ℝ) (h : i ≤ j) :
    layer δ p i ≤ layer δ p j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,e,rfl⟩
  exact belongs δ p (e.trans h)

theorem one (δ : A → Q → Q) (p : Q → ℝ) (w : List A) (a : A) :
    act δ [a] (diff δ p w) = diff δ p (w++[a]) - diff δ p [a] := by
  rw [diff,diff,diff,map_sub,act_cat,sub_sub_sub_cancel_right]

theorem stabilizes (stop : layer δ p (i+1) ≤ layer δ p i) :
    cloud δ p ≤ layer δ p i := by
  have step (a : A) : layer δ p i ≤ (layer δ p (i+1)).comap (act δ [a]) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,h,rfl⟩
    change act δ [a] (diff δ p v) ∈ layer δ p (i+1)
    rw [one]
    exact Submodule.sub_mem _ (belongs δ p (by simpa using h))
      (belongs δ p (by simp))
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  induction w using List.reverseRecOn with
  | nil => exact belongs δ p (by simp)
  | append_singleton v a ih =>
    have e : act δ [a] (diff δ p v) ∈ layer δ p (i+1) := step a ih
    rw [one] at e
    have z := (layer δ p (i+1)).add_mem e (belongs δ p
      (show [a].length ≤ i+1 by simp))
    rw [sub_add_cancel] at z
    exact stop z

theorem complete (δ : A → Q → Q) (p : Q → ℝ) :
    cloud δ p ≤ layer δ p (depth δ p) := by
  have size (i : ℕ) (bad : ¬cloud δ p ≤ layer δ p i) :
      i < finrank ℝ (cloud δ p) ∧ i ≤ finrank ℝ (layer δ p i) := by
    have g : i ≤ finrank ℝ (layer δ p i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have e := ih (fun h ↦ bad (h.trans (along _ _ (Nat.le_succ i))))
        have f : layer δ p i < layer δ p (i+1) := by
          refine ⟨along _ _ (Nat.le_succ i),fun b ↦ bad ?_⟩
          exact (stabilizes b).trans (along _ _ (Nat.le_succ i))
        exact lt_of_le_of_lt e (Submodule.finrank_lt_finrank_of_lt f)
    exact ⟨lt_of_le_of_lt g (Submodule.finrank_lt_finrank_of_lt
      (show layer δ p i < cloud δ p from ⟨inside _ _ _,bad⟩)),g⟩
  by_contra a
  exact (lt_irrefl _) (size _ a).1

theorem detectable (R : Reversal δ p)
    (changes : ∃ v, act δ (v++w) p y ≠ act δ w p y) :
    ∃ u : List A, u.length ≤ depth δ p ∧ act δ w p y < act δ (u++w) p y := by
  by_contra! no
  have ker : layer δ p (depth δ p) ≤
      LinearMap.ker ((LinearMap.proj y).comp (act δ w)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,l,rfl⟩
    change act δ w (diff δ p v) y = 0
    rw [diff,map_sub,← act_cat,Pi.sub_apply,R.flat no l,sub_self]
  obtain ⟨v,e⟩ := changes
  have k := ker (complete δ p (member δ p v))
  change act δ w (diff δ p v) y = 0 at k
  rw [diff,map_sub,← act_cat,Pi.sub_apply] at k
  exact e (sub_eq_zero.mp k)

end Cerny128
