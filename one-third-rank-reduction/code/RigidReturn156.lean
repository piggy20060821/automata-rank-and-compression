/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Suffix112

/-!
# Two-sided control of suffix images of a common set

A minimizing word pays both for its whole image and for the part not
covered by any suffix image of the compulsory set. The two costs behave
differently on the left and on the right.
-/

@[expose] public section

noncomputable section

namespace Cerny156.Rigid

open Finset Cerny104 Cerny105 Cerny112

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {W : Finset Q} {u p v : List A} {t b : ℕ}

def holds (δ : A → Q → Q) (W : Finset Q) (t : ℕ) : Prop :=
  ∀ w : List A, w.length ≤ t → W ⊆ out δ w

/-- The output size and the uncovered part of the output are charged together. -/
def bill (δ : A → Q → Q) (W : Finset Q) (p : List A) : ℕ :=
  (out δ p).card + (out δ p \ forced δ W p).card

theorem holds.before (h : holds δ W t) (c : u.length + p.length ≤ t) :
    forced δ W p ⊆ out δ (u ++ p) :=
  cover (fun w e ↦ h w (e.trans c))

theorem holds.here (h : holds δ W t) (c : p.length ≤ t) :
    forced δ W p ⊆ out δ p := by
  simpa using h.before (u := []) (p := p) (by simpa using c)

theorem forced_app (δ : A → Q → Q) (W : Finset Q) (p v : List A) :
    go δ (forced δ W p) v ⊆ forced δ W (p ++ v) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_go.mp hy
  obtain ⟨w, ⟨l, rfl⟩, h⟩ := mem_forced.mp hx
  refine mem_forced.mpr ⟨w ++ v, ⟨l, by rw [List.append_assoc]⟩, ?_⟩
  rw [go_append]
  exact run_mem h _ _

theorem bill_eq (h : holds δ W t) (c : p.length ≤ t) :
    bill δ W p + (forced δ W p).card = 2 * (out δ p).card := by
  have := card_sdiff_add_card_eq_card (h.here c)
  unfold bill
  omega

theorem loss_left (h : holds δ W t) (c : u.length + p.length ≤ t) :
    bill δ W (u ++ p) + 2 * ((out δ p).card - (out δ (u ++ p)).card) +
      (forced δ W (u ++ p) \ forced δ W p).card = bill δ W p := by
  have s : out δ (u ++ p) ⊆ out δ p := by
    rw [out_append]
    exact go_sub ..
  have := card_le_card s
  have d := card_sdiff_add_card_eq_card (forced_more δ W u p)
  have a := bill_eq (p := p) h (by omega)
  have e := bill_eq (p := u ++ p) h (by rwa [List.length_append])
  omega

theorem loss_right (h : holds δ W t) (c : p.length + v.length ≤ t) :
    bill δ W (p ++ v) + ((out δ p).card - (out δ (p ++ v)).card) +
      (forced δ W (p ++ v) \ go δ (forced δ W p) v).card ≤ bill δ W p := by
  have a := h.here (p := p) (by omega)
  have z := h.here (p := p ++ v) (by rwa [List.length_append])
  have e := card_sdiff_add_card_eq_card (forced_app δ W p v)
  have r := card_sdiff_add_card_eq_card a
  have j := card_sdiff_add_card_eq_card z
  have k := go_le δ (out δ p) v
  have sub : out δ (p ++ v) \ go δ (forced δ W p) v ⊆
      go δ (out δ p \ forced δ W p) v := by
    intro y hy
    obtain ⟨hy, ne⟩ := mem_sdiff.mp hy
    rw [out_append] at hy
    obtain ⟨x, hx, rfl⟩ := mem_go.mp hy
    exact run_mem (mem_sdiff.mpr ⟨hx, fun m ↦ ne (run_mem m _ _)⟩) _ _
  have cap := (card_le_card sub).trans (go_le ..)
  have d := card_sdiff_add_card_eq_card ((forced_app δ W p v).trans z)
  rw [← out_append] at k
  unfold bill
  omega

/-- One short actual suffix controls all subsequent left and right perturbations. -/
theorem two_sided (h : holds δ W t) (b : ℕ) :
    ∃ p : List A, p.length ≤ b * (2 * Fintype.card Q - W.card) ∧
      ∀ u v : List A, u.length + p.length + v.length ≤ t →
        b * (2 * ((out δ p).card - (out δ (u ++ p)).card) +
          (forced δ W (u ++ p) \ forced δ W p).card +
          ((out δ (u ++ p)).card - (out δ (u ++ p ++ v)).card) +
          (forced δ W (u ++ p ++ v) \ go δ (forced δ W (u ++ p)) v).card)
          ≤ u.length + v.length := by
  classical
  let price := fun w : List A ↦ w.length + b * bill δ W w
  have existsPrice : ∃ m : ℕ, ∃ w : List A, price w = m := ⟨_, [], rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec existsPrice
  have opt (w : List A) : price p ≤ price w := by
    rw [hp]
    exact Nat.find_min' existsPrice ⟨w, rfl⟩
  have bound : bill δ W [] ≤ 2 * Fintype.card Q - W.card := by
    have e := bill_eq (p := []) h (by simp)
    have k := card_le_card (forced_root δ W [])
    have r := card_le_univ (out δ [])
    omega
  have base := opt []
  have m := Nat.mul_le_mul_left b bound
  dsimp only [price, List.length_nil] at base
  refine ⟨p, by omega, ?_⟩
  intro u v time
  have l := loss_left (u := u) (p := p) h (by omega)
  have r := loss_right (p := u ++ p) (v := v) h (by rwa [List.length_append])
  have sum := Nat.mul_le_mul_left b (Nat.add_le_add_left r
    (2 * ((out δ p).card - (out δ (u ++ p)).card) +
      (forced δ W (u ++ p) \ forced δ W p).card))
  have w := opt (u ++ p ++ v)
  simp only [price, List.length_append] at w
  rw [← l, Nat.mul_add, Nat.mul_add] at w
  simp only [Nat.mul_add] at sum ⊢
  omega

end Cerny156.Rigid
