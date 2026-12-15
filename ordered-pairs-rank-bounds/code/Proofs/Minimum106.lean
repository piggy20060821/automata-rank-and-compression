/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Reach105

/-!
# The family of minimum images and the part of the state set that they cover
-/

@[expose] public section

noncomputable section

namespace Cerny106

open Finset Cerny104 Cerny105

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {r : ℕ} {I J D X : Finset Q}
    {x y z : Q} {u v w : List A}

structure Minimum (δ : A → Q → Q) (r : ℕ) : Prop where
  lower : ∀ w : List A, r ≤ (out δ w).card
  hit : ∃ w : List A, (out δ w).card = r

def IsMin (δ : A → Q → Q) (r : ℕ) (I : Finset Q) : Prop :=
  I.card = r ∧ ∃ w : List A, out δ w = I

def body (δ : A → Q → Q) (r : ℕ) : Finset Q := by
  classical
  exact univ.filter (fun x ↦ ∃ I, IsMin δ r I ∧ x ∈ I)

theorem mem_body : x ∈ body δ r ↔ ∃ I, IsMin δ r I ∧ x ∈ I := by
  classical
  simp [body]

theorem IsMin.sub (h : IsMin δ r I) : I ⊆ body δ r :=
  fun _ hx ↦ mem_body.mpr ⟨I,h,hx⟩

theorem out_min (e : (out δ w).card = r) : IsMin δ r (out δ w) := ⟨e,w,rfl⟩

namespace Minimum

variable (M : Minimum δ r)
include M

theorem existsSet : ∃ I, IsMin δ r I := by
  obtain ⟨w,h⟩ := M.hit
  exact ⟨_,out_min h⟩

theorem body_large : r ≤ (body δ r).card := by
  obtain ⟨I,h⟩ := M.existsSet
  exact (le_of_eq h.1.symm).trans (card_le_card h.sub)

theorem steps (h : IsMin δ r I) (v : List A) : IsMin δ r (go δ I v) := by
  obtain ⟨e,w,rfl⟩ := h
  rw [← out_append]
  refine ⟨(le_antisymm ?_ (M.lower _)),_,rfl⟩
  rw [out_append,← e]
  exact go_le ..

theorem inj (h : IsMin δ r I) (w : List A) : Set.InjOn (run δ w) ↑I :=
  go_inj (le_of_eq (h.1.trans (M.steps h w).1.symm))

theorem bij (hi : IsMin δ r I) (hw : (out δ w).card = r) : go δ I w = out δ w :=
  eq_of_subset_of_card_le (go_sub ..) (le_of_eq (hw.trans (M.steps hi w).1.symm))

theorem closed : Closed δ (body δ r) := by
  intro a y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨I,h,k⟩ := mem_body.mp hx
  exact (M.steps h [a]).sub (run_mem k δ _)

theorem all_hit (hw : (out δ w).card = r) (v : List A) : (out δ (v++w)).card = r := by
  refine le_antisymm ?_ (M.lower _)
  rw [out_append,← hw]
  exact card_le_card (go_sub ..)

theorem image_size (w : List A) : r ≤ (go δ (body δ r) w).card := by
  obtain ⟨I,h⟩ := M.existsSet
  exact (le_of_eq (M.steps h w).1.symm).trans (card_le_card (go_mono δ h.sub w))

end Minimum

theorem cover : x ∈ go δ (body δ r) w ↔ ∃ I, IsMin δ r I ∧ x ∈ go δ I w := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_go.mp h
    obtain ⟨I,m,z⟩ := mem_body.mp hy
    exact ⟨I,m,run_mem z δ _⟩
  rintro ⟨I,h,hx⟩
  exact go_mono δ h.sub w hx

/-- A minimum kernel separates the points of any minimum image. -/
theorem Minimum.witness (M : Minimum δ r) (h : IsMin δ r I) (x : Q)
    (hw : (out δ w).card = r) : ∃ y ∈ I, run δ w y = run δ w x :=
  mem_go.mp (by rw [M.bij h hw]; exact run_mem (mem_univ x) _ _)

/-- When a variable occurrence becomes universal under prepending, another
    point must vanish, even when some conditions on the state action are absent. -/
theorem Minimum.persistence (M : Minimum δ r)
    (same : go δ (body δ r) (v++w) = go δ (body δ r) w)
    (every : ∀ I, IsMin δ r I → x ∈ go δ I (v++w)) :
    ∀ I, IsMin δ r I → x ∈ go δ I w := by
  intro I hI
  obtain ⟨f,hr⟩ := M.hit
  obtain ⟨y,hy,e⟩ := M.witness (M.steps hI w) x hr
  have m := go_mono δ hI.sub _ hy
  rw [← same,cover] at m
  obtain ⟨J,hJ,k⟩ := m
  exact M.inj (M.steps hJ (v++w)) f k (every J hJ) e ▸ hy

end Cerny106
