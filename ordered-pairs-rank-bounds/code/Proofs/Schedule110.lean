/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Path110

/-!
# A test on finite word ranks alone that applies simultaneously to every large set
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

variable [Fintype Q]

/-- Loss at a horizon. This condition is uniform over actual words. -/
def Loss (δ : A → Q → Q) (h e : ℕ) :=
  ∀ w : List A, w.length ≤ h → Fintype.card Q ≤ (out δ w).card + e

/-- The schedule uses only n, horizons and loss bounds. No pair or set of sources is given. -/
inductive Windows (δ : A → Q → Q) (b : ℕ) : ℕ → ℕ → Prop where
  | nil (t : ℕ) : Windows δ b 0 t
  | more {i h s M d e L : ℕ} :
      Windows δ b i h → h ≤ s+1 →
      Fintype.card Q < M * (d+1) →
      Loss δ (h + (Fintype.card Q-1)) e →
      Fintype.card Q * (b * (d+e+1)) ≤ Fintype.card Q + 2 * (s+1) →
      s+1 + M * (h + (Fintype.card Q-1)) ≤ L →
      Windows δ b (i+1) L

theorem Windows.chain (plan : Windows δ b i t) (sc : TransitiveAction δ)
    (late : Beyond δ t) : ∃ j ≤ t, Chain δ univ b i j := by
  induction plan with
  | nil t => exact ⟨t,le_rfl,.start _⟩
  | @more i h s M d e L _ c count floor room budget ih =>
    have p : 0 < Fintype.card Q := by
      obtain ⟨x,_,_⟩ := late
      exact Fintype.card_pos_iff.mpr ⟨x⟩
    obtain ⟨j,le,r⟩ := ih (late.earlier (by omega))
    have back := return_whole (h:=j) (e:=e) sc
      (fun w m ↦ floor w (by omega))
    have peakNow := (late.earlier (show s ≤ L by omega)).peak
    have pay := Nat.le_of_mul_le_mul_left (room.trans peakNow) p
    have good : 0 < peak δ univ (s+1) := by
      by_contra miss
      rw [show peak δ univ (s+1)=0 by omega,Nat.mul_zero] at peakNow
      omega
    exact r.select back (M:=M) (d:=d) (by rwa [card_univ]) (by omega) good pay
      ((Nat.add_le_add_left (Nat.mul_le_mul_left M (Nat.add_le_add_right le _)) _).trans budget)

theorem Windows.bound (plan : Windows δ b i t) (sc : TransitiveAction δ)
    (hard : Hard δ X t) (drop : ∃ v, (go δ X v).card < X.card) :
    (i+1)*(b*X.card) ≤ (b+i)*Fintype.card Q := by
  obtain ⟨j,c,p⟩ := plan.chain sc (beyond_hard hard drop)
  simpa only [card_univ] using p.capacity (subset_univ X) (hard.down c)

theorem Windows.fast (plan : Windows δ b i t) (sc : TransitiveAction δ)
    (large : (b+i)*Fintype.card Q < (i+1)*(b*X.card))
    (drop : ∃ v, (go δ X v).card < X.card) :
    ∃ w : List A, w.length ≤ t ∧ (go δ X w).card < X.card := by
  by_contra miss
  apply (not_le.mpr large) (plan.bound sc _ drop)
  exact hard_iff.mpr fun w c ↦ le_antisymm (go_le ..) (le_of_not_gt fun z ↦ miss ⟨w,c,z⟩)

theorem cheap (drop : ∃ v, (go δ X v).card < X.card) :
    ∃ w : List A, w.length ≤ Fintype.card Q * (Fintype.card Q - 1) / 2 ∧
      (go δ X w).card < X.card := by
  let n := Fintype.card Q
  have p : 0 < n := by
    obtain ⟨v,l⟩ := drop
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < X.card by omega)
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  by_contra miss
  have h : Hard δ X (n*(n-1)/2) := hard_iff.mpr fun w c ↦
    le_antisymm (go_le ..) (le_of_not_gt fun z ↦ miss ⟨w,c,z⟩)
  have l : n + 2*(n*(n-1)/2+1) ≤ n*n := (beyond_hard h drop).limit
  rw [Nat.mul_sub,Nat.mul_one] at l
  omega

end Cerny110

