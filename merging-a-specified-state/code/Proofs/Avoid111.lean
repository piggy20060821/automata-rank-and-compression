/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Images111

/-!
# The exact cost of avoiding at least one protected point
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

variable [Fintype Q]

def other (P : Finset Q) := univ \ P
@[simp] theorem mem_other : x ∈ other P ↔ x ∉ P := by simp [other]

theorem other_count (P : Finset Q) :
    (other P).card = Fintype.card Q - P.card := by
  rw [other,card_sdiff_of_subset (subset_univ _),card_univ]

/-- Every word through the horizon retains all of P. -/
def Mandatory (δ : A → Q → Q) (P : Finset Q) (t : ℕ) : Prop :=
  ∀ w : List A, w.length ≤ t → P ⊆ out δ w

theorem Mandatory.lower (b : Mandatory δ P t) (c : s ≤ t) : Mandatory δ P s :=
  fun w h ↦ b w (h.trans c)

theorem Mandatory.zero (δ : A → Q → Q) (P : Finset Q) : Mandatory δ P 0 := by
  intro w hw
  rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0),out,go_nil]
  exact subset_univ _

namespace Wiring
variable (W : Wiring δ P)

theorem closed : Closed W.machine (other P) := by
  intro a x h
  obtain ⟨x,mx,rfl⟩ := mem_image.mp h
  exact mem_other.mpr (W.stays a (mem_other.mp mx))

theorem peel_word (b : Mandatory δ P t) (h : w.length ≤ t) :
    go W.machine (other P) w = out δ w \ P := by
  induction w using List.reverseRecOn with
  | nil => rw [out,go_nil,go_nil]; rfl
  | append_singleton u a ih =>
    have h' : u.length ≤ t := by simp only [List.length_append,List.length_singleton] at h; omega
    have good := b _ h
    rw [out_append,go_one] at good
    rw [go_append,out_append,go_one,go_one,ih h',W.peel (b _ h') good]

/-- The rank identity includes the very first loss of a protected point. -/
theorem rank_snoc (b : Mandatory δ P t) (h : w.length ≤ t) (a : A) :
    (out δ (w ++ [a])).card =
    P.card + (go W.machine (other P) (w ++ [a])).card := by
  rw [out_append,go_append,go_one,go_one,W.peel_word b h]
  exact W.rank (b _ h) a

theorem survives_snoc (b : Mandatory δ P t) (h : w.length ≤ t) (a : A) :
    P ⊆ out δ (w ++ [a]) ↔ marks δ P a ⊆ go W.machine (other P) (w ++ [a]) := by
  rw [out_append,go_append,go_one,go_one,W.peel_word b h]
  exact W.fill (b _ h) a

/-- All tests run entirely in the smaller closed region. -/
theorem avoid (t : ℕ) :
    Mandatory δ P t ↔ ∀ (w : List A) (a : A), w.length < t →
      marks δ P a ⊆ go W.machine (other P) (w ++ [a]) := by
  constructor
  · intro b w a h
    exact (W.survives_snoc b h.le a).mp (b _ (by simp; omega))
  induction t with
  | zero => exact fun _ ↦ Mandatory.zero _ _
  | succ t ih =>
    intro all
    have b := ih (fun w a h ↦ all w a (by omega))
    intro w h
    cases w using List.reverseRecOn with
    | nil => exact Mandatory.zero δ P [] le_rfl
    | append_singleton u a =>
      simp only [List.length_append, List.length_singleton] at h
      exact (W.survives_snoc b (w:=u) (by omega) a).mpr (all u a (by omega))

theorem first_image (b : Mandatory δ P 1) (a : A) :
    (other P).image (W.machine a) = univ.image (δ a) \ P :=
  W.peel (subset_univ _) (b [a] le_rfl)

end Wiring

end Cerny111

