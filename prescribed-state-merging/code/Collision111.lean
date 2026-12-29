/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Avoid111

/-!
# Removing a protected set preserves the cost of a first collision
-/

@[expose] public section

noncomputable section

namespace Cerny111

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}


open Cerny110

variable {P S T : Finset Q} {p : Q} {β : A → Q → Q}

def Safe (δ : A → Q → Q) (P : Finset Q) (t : ℕ) : Prop :=
  ∀ w : List A, w.length ≤ t → ∀ ⦃p⦄, p ∈ P → ∀ ⦃y⦄, run δ w p = run δ w y → p = y

omit [DecidableEq Q] in
theorem Safe.lower (b : Safe δ P t) (c : s ≤ t) : Safe δ P s :=
  fun w h ↦ b w (h.trans c)

omit [DecidableEq Q] in
theorem Safe.clean (b : Safe δ P t) (c : 1 ≤ t) : Clean δ P :=
  fun a ↦ b [a] c

namespace Wiring
variable (W : Wiring δ P)

/-- The starting pair has both outputs outside P and at least one marked.
This works even if some point of P is avoidable in one step. -/
def SafeTest (t : ℕ) : Prop :=
  ∀ (a : A) (v : List A), v.length < t → ∀ ⦃p⦄, p ∈ P → δ a p ∉ P →
    ∀ ⦃y⦄, δ a y ∉ P →
      run W.machine v (δ a p) = run W.machine v (δ a y) → δ a p = δ a y

theorem original_to_cut (good : W.SafeTest t) (h : w.length ≤ t)
    (eq : run δ w x = run δ w y) :
    x = y ∨ (x ∉ P ∧ y ∉ P ∧ run W.machine w x = run W.machine w y) := by
  induction w generalizing x y with
  | nil => exact Or.inl eq
  | cons a w ih =>
    simp only [List.length_cons] at h
    rw [run_cons,run_cons] at eq
    have two : δ a x = δ a y ∨ (δ a x ∉ P ∧ δ a y ∉ P ∧
        run W.machine w (δ a x) = run W.machine w (δ a y)) :=
      ih (by omega) eq
    by_cases mx : x ∈ P
    · refine Or.inl (W.clean a mx ?_)
      rcases two with r | ⟨nx,ny,c⟩
      · exact r
      · exact good a w h mx nx ny c
    by_cases my : y ∈ P
    · refine Or.inl (W.clean a my ?_).symm
      rcases two with r | ⟨nx,ny,c⟩
      · exact r.symm
      · exact good a w h my ny nx c.symm
    refine Or.inr ⟨mx,my,?_⟩
    rw [run_cons,run_cons]
    rcases two with r | ⟨nx,ny,c⟩
    · rw [(W.agree mx my).mpr r]
    · rwa [machine,machine,W.outside_fixed nx,W.outside_fixed ny]

theorem physical (good : Safe δ P t) (h : w.length < t)
    (hx : x ∉ P) (hy : y ∉ P) (eq : run W.machine w x = run W.machine w y) :
    run δ w x = run δ w y := by
  induction w generalizing x y with
  | nil => exact eq
  | cons a w ih =>
    simp only [List.length_cons] at h
    rw [run_cons,run_cons] at eq
    have after := ih (by omega) (W.stays a hx) (W.stays a hy) eq
    rw [run_cons,run_cons]
    have pre : ∀ {z}, z ∉ P → ∃ z', δ a z' = W.machine a z := by
      intro z mz
      by_cases e : W.machine a z ∈ marks δ P a
      · obtain ⟨p,_,hp⟩ := mem_image.mp (mem_sdiff.mp e).1
        exact ⟨p,hp⟩
      exact ⟨z,(W.unchanged e).symm⟩
    have step : ∀ {i j}, W.machine a i ∈ marks δ P a → j ∉ P →
        run δ w (W.machine a i) = run δ w (W.machine a j) →
        W.machine a i = W.machine a j := by
      intro i j mi mj e
      obtain ⟨p,mp,hp⟩ := mem_image.mp (mem_sdiff.mp mi).1
      obtain ⟨r,hr⟩ := pre mj
      rw [← hp,← hr] at e ⊢
      exact congrArg (δ a) (good (a :: w) (by simp; omega) mp e)
    by_cases mx : W.machine a x ∈ marks δ P a
    · rw [(W.agree hx hy).mp (step mx hy after)]
    by_cases my : W.machine a y ∈ marks δ P a
    · rw [(W.agree hy hx).mp (step my hx after.symm)]
    rwa [W.unchanged mx,W.unchanged my] at after

theorem collision (t : ℕ) : Safe δ P t ↔ W.SafeTest t := by
  constructor
  · intro h a v c p mp nx y ny eq
    exact congrArg (δ a) (h (a :: v) c mp (W.physical (w:=v) h c nx ny eq))
  intro g v c p mp y eq
  exact (W.original_to_cut g c eq).resolve_right (fun b ↦ b.1 mp)

variable [Fintype Q]

/-- With one-step coverage the companion set is exactly the new image of that letter. -/
theorem cost (b : Mandatory δ P 1) (t : ℕ) :
    Safe δ P t ↔ ∀ (a : A) (v : List A), v.length < t →
      ∀ ⦃x⦄, x ∈ marks δ P a →
      ∀ ⦃y⦄, y ∈ (other P).image (W.machine a) →
        run W.machine v x = run W.machine v y → x = y := by
  rw [W.collision t]
  constructor
  · intro g a v h x mx y my e
    obtain ⟨mx,nx⟩ := mem_sdiff.mp mx
    obtain ⟨p,mp,rfl⟩ := mem_image.mp mx
    rw [W.first_image b] at my
    obtain ⟨my,ny⟩ := mem_sdiff.mp my
    obtain ⟨q,_,rfl⟩ := mem_image.mp my
    exact g a v h mp nx ny e
  intro g a v h p mp nx y ny e
  refine g a v h (mem_sdiff.mpr ⟨mem_image_of_mem _ mp,nx⟩) ?_ e
  rw [W.first_image b]
  exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),ny⟩

end Wiring

end Cerny111
