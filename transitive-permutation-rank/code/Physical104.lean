/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Joining104
public import Exit104

/-!
# Physical word action and automatic collapses after the paid suffix
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

variable {Q A : Type*} [DecidableEq Q]

def act (δ : A → Q → Q) (a : A) (X : Finset Q) := X.image (δ a)

theorem act_run (δ : A → Q → Q) (w : List A) (X : Finset Q) :
    run (act δ) w X = X.image (run δ w) := by
  induction w generalizing X with
  | nil => change X = X.image id; simp
  | cons a w ih =>
    rw [run_cons,ih,act,image_image]
    rfl

variable [Fintype Q] {δ : A → Q → Q}

def rk (δ : A → Q → Q) (w : List A) := (univ.image (run δ w)).card

def Sync (δ : A → Q → Q) := ∃ w : List A, ∀ x y, run δ w x = run δ w y

namespace Family

variable {F : Family Q} {s h : ℕ} {E : Finset Q} {u v : List A}

def Stable (F : Family Q) (δ : A → Q → Q) : Prop :=
  ∀ a E, E ∈ F.sets → E.image (δ a) ∈ F.sets

theorem Stable.words (cl : F.Stable δ) (w : List A) (he : E ∈ F.sets) :
    E.image (run δ w) ∈ F.sets := by
  induction w generalizing E with
  | nil => simpa [show run δ [] = id from rfl]
  | cons a w ih =>
    have h' := ih (cl a E he)
    rw [image_image] at h'
    exact h'

theorem Stable.preserves (cl : F.Stable δ) (a : A) (s : ℕ) {x y : Q}
    (eq : box (F.below s) x = box (F.below s) y) :
    box (F.below s) (δ a x) = box (F.below s) (δ a y) := by
  apply box_value (fun z ↦ box (F.below s) (δ a z)) _ eq
  intro D hd x hx y hy
  obtain ⟨t,k⟩ := mem_below.mp hd
  have j : D.image (δ a) ∈ F.below s :=
    mem_below.mpr ⟨cl a _ t,lt_of_le_of_lt card_image_le k⟩
  exact box_eq (.part j) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

theorem Stable.nonincrease (cl : F.Stable δ) (a : A) (s : ℕ) (E : Finset Q) :
    F.charge s (E.image (δ a)) ≤ F.charge s E := by
  unfold charge width
  rw [image_image]
  exact count_factor _ _ fun _ _ _ _ e ↦ cl.preserves a s e

theorem Stable.leaves (cl : F.Stable δ) (he : E ∈ F.sets) (sz : E.card ≤ s)
    (out : E ∉ F.sites h s) (w : List A) : E.image (run δ w) ∉ F.sites h s := by
  induction w generalizing E with
  | nil => simpa only [show run δ [] = id from rfl,image_id] using out
  | cons a w ih =>
    have smaller : (E.image (δ a)).card ≤ s := card_image_le.trans sz
    have out' : E.image (δ a) ∉ F.sites h s := by
      intro u
      obtain ⟨_,z,t⟩ := mem_sites.mp u
      have c : (E.image (δ a)).card ≤ E.card := card_image_le
      exact out (mem_sites.mpr ⟨he,by omega,t.trans (cl.nonincrease _ _ _)⟩)
    have q := ih (cl a _ he) smaller out'
    rw [image_image] at q
    exact q

/-- Occupied sites after a specified physical word. -/
def leftSites (F : Family Q) (δ : A → Q → Q) (h s : ℕ) (w : List A) :=
  live (act δ) (F.sites h s) w

theorem left_sub (F : Family Q) (δ : A → Q → Q) (h s : ℕ) (v : List A) :
    F.leftSites δ h s v ⊆ F.sites h s := live_sub _ _ _

/-- Only injective images of members of the level under consideration are stored.
Outside that level a transition is sent to a fixed sink. -/
def move (F : Family Q) (δ : A → Q → Q) (h s : ℕ) (a : A) (E : Finset Q) :=
  if E ∈ F.sites h s then act δ a E else ∅

theorem empty_out (F : Family Q) (s : ℕ) (hh : 3 ≤ h) : ∅ ∉ F.sites h s := by
  intro ho
  have k := (mem_sites.mp ho).2.2.trans (width_le_card _ _)
  rw [card_empty] at k
  omega

theorem stay_out (F : Family Q) (δ : A → Q → Q) (s : ℕ) (hh : 3 ≤ h) :
    NoReturn (F.move δ h s) (F.sites h s) := by
  intro a E he
  by_contra cold
  rw [move,ite_eq_right cold] at he
  exact F.empty_out s hh he

theorem move_hit (cl : F.Stable δ) (hh : 3 ≤ h)
    (he : E ∈ F.sets) (sz : E.card ≤ s) (w : List A) :
    run (F.move δ h s) w E ∈ F.sites h s ↔ E.image (run δ w) ∈ F.sites h s := by
  induction w generalizing E with
  | nil => simp [show run δ [] = id from rfl]
  | cons a w ih =>
    by_cases e : E ∈ F.sites h s
    · rw [run_cons,move,ite_eq_left e,act,ih (cl a _ he) (card_image_le.trans sz),image_image]
      rfl
    exact iff_of_false (fun t ↦ e ((F.stay_out δ s hh).words _ _ t))
      (cl.leaves he sz e _)

theorem move_eq (cl : F.Stable δ) (he : E ∈ F.sets) (sz : E.card ≤ s)
    (w : List A) (hv : E.image (run δ w) ∈ F.sites h s) :
    run (F.move δ h s) w E = E.image (run δ w) := by
  induction w generalizing E with
  | nil => simp [show run δ [] = id from rfl]
  | cons a w ih =>
    have e : E ∈ F.sites h s := by
      by_contra h'
      exact cl.leaves he sz h' _ hv
    rw [run_cons,move,ite_eq_left e,act]
    have h' : (E.image (δ a)).image (run δ w) ∈ F.sites h s := by
      rw [image_image]
      exact hv
    rw [ih (cl a _ he) (card_image_le.trans sz) h',image_image]
    rfl

theorem purchase (cl : F.Stable δ) (sync : Sync δ) (hh : 3 ≤ h)
    (j : ℕ) (le : j ≤ (F.sites h s).card) :
    ∃ v : List A, v.length ≤ tri j ∧ (F.leftSites δ h s v).card + j ≤ (F.sites h s).card := by
  have reach : ∀ E ∈ F.sites h s, ∃ w : List A, run (F.move δ h s) w E ∉ F.sites h s := by
    intro E he
    obtain ⟨he',sz,_⟩ := mem_sites.mp he
    obtain ⟨w,hw⟩ := sync
    refine ⟨w,fun hm ↦ ?_⟩
    have q := (move_hit cl hh he' sz.le w).mp hm
    have b := (mem_sites.mp q).2.2.trans (width_le_card _ _)
    have u : (E.image (run δ w)).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro _ hx _ hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hy
      exact hw x y
    omega
  obtain ⟨v,hv,z⟩ := pay_sites (F.stay_out δ s hh) reach j le
  refine ⟨v,hv,le_trans (Nat.add_le_add_right (card_le_card ?_) _) z⟩
  intro Y hy
  obtain ⟨q,t⟩ := mem_inter.mp hy
  refine mem_inter.mpr ⟨?_,t⟩
  obtain ⟨E,he,rfl⟩ := mem_image.mp q
  obtain ⟨he',sz,_⟩ := mem_sites.mp he
  rw [act_run] at t ⊢
  exact mem_image.mpr ⟨E,he,move_eq cl he' sz.le v t⟩

end Family

end Cerny104
