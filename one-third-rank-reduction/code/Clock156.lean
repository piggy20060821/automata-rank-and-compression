/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import FrameBook156

/-!
# A common price schedule for all real continuations
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Reserve

open Finset Cerny104 Cerny105 Cerny110 Cerny151 Cerny154 Cerny156.Book Cerny156.Rigid
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z W U : Finset Q} {B : Finset (Q × Q)} {x y z : Q}
    {u v w p : List A} {h L b H T M K c k j m d q i t r s a : ℕ}
    {𝒞 : Finset Q → Prop}

/-- The least time at which the physical conflict is recorded.
At L+1 it is vacuous, so a least time exists. -/
def price (δ : A → Q → Q) (h L : ℕ) (x y : Q) : ℕ :=
  Nat.find (show ∃ j, Mutual δ h L j x y from
    ⟨L+1,by constructor <;> intro p e <;> omega⟩)

theorem price_hit : Mutual δ h L (price δ h L x y) x y :=
  by
    unfold price
    exact Nat.find_spec (show ∃ j, Mutual δ h L j x y from
      ⟨L+1,by constructor <;> intro p e <;> omega⟩)

theorem price_le (e : Mutual δ h L t x y) : price δ h L x y ≤ t :=
  Nat.find_min' _ e

def ticks (δ : A → Q → Q) (h L H : ℕ) (B : Finset (Q × Q)) (t : ℕ) : ℕ :=
  (Ioc H t \ B.image (fun e ↦ price δ h L e.1 e.2 + 1)).card

theorem floor_ticks (ht : t ≤ H) : ticks δ h L H B t = 0 := by
  simp [ticks,Ioc_eq_empty_of_le ht]

theorem room_ticks : T ≤ H + B.card + ticks δ h L H B T := by
  unfold ticks
  let f := fun e : Q × Q ↦ price δ h L e.1 e.2 + 1
  have a := le_card_sdiff (B.image f) (Ioc H T)
  have b := card_image_le (s:=B) (f:=f)
  rw [Nat.card_Ioc] at a
  change T ≤ H + B.card + (Ioc H T \ B.image f).card
  omega

theorem ticks_mono : Monotone (ticks δ h L H B) :=
  fun _ _ a ↦ card_le_card (sdiff_subset_sdiff (Ioc_subset_Ioc le_rfl a) (Subset.refl _))

theorem ticks_step : ticks δ h L H B (t+1) ≤ ticks δ h L H B t + 1 := by
  unfold ticks
  apply le_trans _ (card_insert_le (t+1) _)
  apply card_le_card
  intro u e
  obtain ⟨a,b⟩ := mem_sdiff.mp e
  obtain ⟨c,d⟩ := mem_Ioc.mp a
  apply mem_insert.mpr
  exact or_iff_not_imp_left.mpr fun h ↦ mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨c,by omega⟩,b⟩

theorem flat (hit : (x,y) ∈ B) (jp : price δ h L x y = t) :
    ticks δ h L H B (t+1) ≤ ticks δ h L H B t := by
  apply card_le_card
  intro u e
  obtain ⟨a,b⟩ := mem_sdiff.mp e
  obtain ⟨c,d⟩ := mem_Ioc.mp a
  have no : u ≠ t+1 := fun l ↦ b (mem_image.mpr ⟨(x,y),hit,(congrArg Nat.succ jp).trans l.symm⟩)
  exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨c,by omega⟩,b⟩

theorem price_step :
    price δ h L x y ≤ u.length + price δ h L (run δ u x) (run δ u y) := by
  exact price_le (Mutual.pull (u:=u) price_hit)

#print axioms price_hit
#print axioms room_ticks
#print axioms ticks_step
#print axioms flat

end Reserve

end Cerny156
