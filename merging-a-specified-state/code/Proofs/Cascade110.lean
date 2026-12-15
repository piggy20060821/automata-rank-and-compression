/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Shell110

/-!
# Iteration on disjoint time intervals, with no hypothesis on the alphabet
-/

@[expose] public section

noncomputable section

namespace Cerny110

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

/-- A certificate involving two times and the region only. -/
def Step (δ : A → Q → Q) (Y : Finset Q) (b h t : ℕ) :=
  ∃ R s e, h ≤ t ∧ R+s ≤ t ∧ Return δ Y h R e ∧
    b * bill δ Y s t e ≤ peak δ Y t ∧ 0 < peak δ Y t

/-- All sufficiently early annuli have to be paid for on the same vertex set. -/
inductive Chain (δ : A → Q → Q) (Y : Finset Q) (b : ℕ) : ℕ → ℕ → Prop where
  | start (t : ℕ) : Chain δ Y b 0 t
  | link {i h t : ℕ} : Chain δ Y b i h → Step δ Y b h t → Chain δ Y b (i+1) t

theorem Step.grow (step : Step δ Y b h t) (sub : X ⊆ Y) (hard : Hard δ X t) :
    b * X.card + b * (zone δ Y X h).card ≤
      b * (zone δ Y X t).card + (zone δ Y X h).card := by
  obtain ⟨R,s,e,c,d,back,cost,pos⟩ := step
  have l := shell back d c sub hard
  let k := peak δ Y t
  let U := zone δ Y X h
  let V := zone δ Y X t
  have f : b * X.card ≤ b * (V \ U).card + U.card := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
    apply (Nat.mul_le_mul_left b l).trans
    rw [Nat.left_distrib,Nat.mul_left_comm b U.card]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ cost)
  have sz : (V \ U).card + U.card = V.card :=
    card_sdiff_add_card_eq_card (zone_mono δ Y X c)
  change _ + b * U.card ≤ b * V.card + U.card
  rw [← sz,Nat.mul_add]
  omega

theorem Chain.price (p : Chain δ Y b i t) (sub : X ⊆ Y) (hard : Hard δ X t) :
    (i+1) * (b * X.card) ≤ b * (zone δ Y X t).card + i * Y.card := by
  induction p with
  | start t =>
    simpa only [zero_add,one_mul,zero_mul,add_zero] using
      Nat.mul_le_mul_left b (card_le_card (zone_self δ sub t))
  | @link i h t _ step ih =>
    have l := ih (hard.down (by obtain ⟨_,_,_,c,_⟩ := step; exact c))
    have g := step.grow sub hard
    have u := card_le_card (zone_sub δ Y X h)
    rw [Nat.succ_mul (i+1),Nat.succ_mul i Y.card]
    omega

theorem Chain.capacity (p : Chain δ Y b i t) (sub : X ⊆ Y) (hard : Hard δ X t) :
    (i+1) * (b * X.card) ≤ (b+i) * Y.card := by
  rw [Nat.add_mul b i]
  exact (p.price sub hard).trans
    (Nat.add_le_add (Nat.mul_le_mul_left b (card_le_card (zone_sub ..))) le_rfl)

theorem Chain.drop (p : Chain δ Y b i t) (sub : X ⊆ Y)
    (large : (b+i)*Y.card < (i+1)*(b*X.card)) :
    ∃ w : List A, w.length ≤ t ∧ (go δ X w).card < X.card := by
  by_contra miss
  apply (not_le.mpr large) (p.capacity sub _)
  apply hard_iff.mpr
  intro w c
  exact le_antisymm (go_le ..) (le_of_not_gt fun l ↦ miss ⟨w,c,l⟩)

variable [Fintype Q]

theorem Chain.from_any (p : Chain δ (out δ v) b i t)
    (large : (b+i)*(out δ v).card < (i+1)*(b*X.card)) :
    ∃ w : List A, w.length ≤ v.length+t ∧ (go δ X w).card < X.card := by
  by_cases c : (go δ X v).card < X.card
  · exact ⟨v,by omega,c⟩
  have eq := le_antisymm (go_le δ X v) (le_of_not_gt c)
  obtain ⟨u,d,l⟩ := p.drop (go_sub δ X v) (by rwa [eq])
  exact ⟨v++u, by rw [List.length_append]; omega, by rwa [go_append,← eq]⟩

end Cerny110
