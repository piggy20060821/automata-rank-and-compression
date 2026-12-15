/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Common110
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A two-radius growth inequality for every resistant subset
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

theorem inner_count (back : Return δ Y h R e) (cost : R+s ≤ t)
    (sub : X ⊆ Y) (hard : Hard δ X t) (m : y ∈ zone δ Y X h) :
    (near δ X t y).card + peak δ Y s ≤ peak δ Y t + e + 1 := by
  obtain ⟨x,mx,hy⟩ := mem_zone.mp m
  obtain ⟨my,cheap⟩ := mem_near.mp hy
  have high := back.together cost (sub mx) my cheap
  let I := near δ Y t x ∩ near δ Y t y
  let J := near δ X t y
  have u : I ∪ J ⊆ near δ Y t y := by
    apply union_subset inter_subset_right
    exact fun _ a ↦ mem_near.mpr ⟨sub (mem_near.mp a).1,(mem_near.mp a).2⟩
  have i : I ∩ J ⊆ {x} := by
    intro z mz
    obtain ⟨mi,mj⟩ := mem_inter.mp mz
    exact mem_singleton.mpr (hard mx (mem_near.mp mj).1
      (mem_near.mp (mem_inter.mp mi).1).2).symm
  have a := (card_le_card u).trans (card_near my δ t)
  have b := card_le_card i
  rw [card_singleton] at b
  have c := card_inter_add_card_union I J
  change peak δ Y s ≤ I.card + e at high
  change J.card + _ ≤ _
  omega

theorem flip_count (δ : A → Q → Q) (Y X : Finset Q) (t : ℕ) :
    ∑ x ∈ X, (near δ Y t x).card = ∑ y ∈ zone δ Y X t, (near δ X t y).card := by
  classical
  have f (S : Finset Q) (z : Q) :
      (near δ S t z).card = ∑ a ∈ S, if MeetBy δ t z a then 1 else 0 := by
    rw [card_eq_sum_ones]
    exact sum_filter _ _
  have g : ∑ y ∈ zone δ Y X t, (near δ X t y).card = ∑ y ∈ Y, (near δ X t y).card := by
    apply sum_subset (zone_sub ..)
    intro y my no
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x mem
    obtain ⟨mx,cheap⟩ := mem_near.mp mem
    exact no (mem_zone.mpr ⟨x,mx,mem_near.mpr ⟨my,cheap.swap⟩⟩)
  rw [g]
  simp_rw [f]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [show MeetBy δ t x y ↔ MeetBy δ t y x from ⟨MeetBy.swap,MeetBy.swap⟩]

/-- Loss in the maximum and loss of rank are on the same scale. -/
def bill (δ : A → Q → Q) (Y : Finset Q) (s t e : ℕ) :=
  peak δ Y t + e + 1 - peak δ Y s

theorem shell (back : Return δ Y h R e) (cost : R+s ≤ t) (ht : h ≤ t)
    (sub : X ⊆ Y) (hard : Hard δ X t) :
    X.card * peak δ Y t ≤
      (zone δ Y X t \ zone δ Y X h).card * peak δ Y t +
      (zone δ Y X h).card * bill δ Y s t e := by
  let k := peak δ Y t
  let c := k + e - peak δ Y s
  let g := fun y ↦ (near δ X t y).card
  have p := peak_mono δ Y (show s ≤ t by omega)
  have a : X.card * k ≤ (∑ x ∈ X, (near δ Y t x).card) + X.card*c := by
    have z : ∑ _x ∈ X, k ≤ ∑ x ∈ X, ((near δ Y t x).card + c) := by
      apply sum_le_sum
      intro x mx
      have low := back.lower cost (sub mx)
      dsimp [c,k]
      omega
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] using z
  rw [flip_count,← sum_sdiff (f:=g) (zone_mono δ Y X ht)] at a
  have j : (∑ y ∈ zone δ Y X h, g y) + X.card * c ≤
      (zone δ Y X h).card * bill δ Y s t e := by
    rw [← sum_sdiff (f:=g) (zone_self δ sub h), Nat.add_assoc,
      ← card_sdiff_add_card_eq_card (zone_self δ sub h), Nat.add_mul]
    apply Nat.add_le_add
    · rw [← Nat.cast_id (zone δ Y X h \ X).card,← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro y my
      have f := inner_count back cost sub hard (mem_sdiff.mp my).1
      dsimp only [g,bill]
      omega
    have z : ∑ y ∈ X, (g y + c) ≤ ∑ _y ∈ X, bill δ Y s t e := by
      apply sum_le_sum
      intro y my
      have inc : near δ X t y ⊆ {y} := fun _ a ↦ mem_singleton.mpr
        (hard my (mem_near.mp a).1 (mem_near.mp a).2).symm
      have z' := card_le_card inc
      rw [card_singleton] at z'
      dsimp only [g,bill,c,k]
      omega
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] using z
  have l : ∑ y ∈ zone δ Y X t \ zone δ Y X h, g y ≤
      (zone δ Y X t \ zone δ Y X h).card * k := by
    rw [← Nat.cast_id (zone δ Y X t \ zone δ Y X h).card,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro y my
    have sy : near δ X t y ⊆ near δ Y t y :=
      fun _ b ↦ mem_near.mpr ⟨sub (mem_near.mp b).1,(mem_near.mp b).2⟩
    exact (card_le_card sy).trans (card_near (zone_sub _ _ _ _ (mem_sdiff.mp my).1) δ t)
  rw [Nat.add_assoc] at a
  exact a.trans (Nat.add_le_add l j)

end Cerny110
