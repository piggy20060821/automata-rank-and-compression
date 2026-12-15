/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cascade110

/-!
# Selecting disjoint ranges by peak growth and a loss allowance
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

omit [DecidableEq Q] in
/-- A block of M possible starting times contains an acceptable increment. -/
theorem band (δ : A → Q → Q) (Y : Finset Q) (s R : ℕ) {M d : ℕ}
    (big : Y.card < M * (d+1)) :
    ∃ i < M, peak δ Y (s+i*R+R) ≤ peak δ Y (s+i*R)+d := by
  by_contra bad
  have count : ∀ j ≤ M, j*(d+1) ≤ peak δ Y (s+j*R) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro lim
      have z := ih (by omega)
      have p : peak δ Y (s+j*R)+d < peak δ Y (s+j*R+R) :=
        lt_of_not_ge fun g ↦ bad ⟨j,lim,g⟩
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc s]
      omega
  exact (not_le.mpr big) ((count M le_rfl).trans (peak_cap ..))

/-- The premise involving s can itself be read from a pair path. -/
theorem Chain.select (p : Chain δ Y b i h) (back : Return δ Y h R e)
    {M d L : ℕ} (big : Y.card < M * (d+1))
    (hs : h ≤ s) (pos : 0 < peak δ Y s)
    (prev : b * (d+e+1) ≤ peak δ Y s) (budget : s + M * R ≤ L) :
    ∃ t ≤ L, Chain δ Y b (i+1) t := by
  obtain ⟨j,c,l⟩ := band δ Y s R big
  let t := s+j*R+R
  have up : t ≤ L := by
    have g := Nat.mul_le_mul_right R (show j+1 ≤ M from c)
    rw [Nat.succ_mul] at g
    dsimp [t]
    omega
  have st : s ≤ t := by unfold t; omega
  have a := peak_mono δ Y st
  refine ⟨t,up,.link p ⟨R,s+j*R,e,hs.trans st,?_,back,?_,pos.trans_le a⟩⟩
  · dsimp [t]; omega
  apply le_trans _ (prev.trans a)
  apply Nat.mul_le_mul_left
  dsimp [bill,t]
  omega

/-- If a block starts with at least twice the required rank allowance and fails to
produce a step, the excess over the allowance at least doubles in b increments. -/
theorem twice {g : ℕ → ℕ} {L : ℕ}
    (base : b*L ≤ g 0) (h : 0 < b) (mono : Monotone g)
    (bad : ∀ j < b, g (j+1) < b * (g (j+1) + L - g j)) :
    2*g 0 ≤ g b + b*L := by
  have growth : ∀ j ≤ b, b*g 0 + j*(g 0 - b*L) ≤ b*g j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro c
      have p := ih (by omega)
      have k := bad j c
      have inc := mono (Nat.zero_le (j+1))
      rw [Nat.mul_sub,Nat.mul_add] at k
      rw [Nat.succ_mul j]
      omega
  have z := growth b le_rfl
  rw [← Nat.mul_add] at z
  have l := Nat.le_of_mul_le_mul_left z h
  omega

theorem geometric {g : ℕ → ℕ} {L r : ℕ} (h : 0 < b) (mono : Monotone g)
    (big : g (r*b) < 2^r * (g 0 - b*L)) :
    ∃ j < r*b, b*(g (j+1)+L-g j) ≤ g (j+1) := by
  by_contra miss
  have start : b*L < g 0 := by
    by_contra bad
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero] at big
    omega
  have grow : ∀ i ≤ r, 2^i * (g 0 - b * L) + b * L ≤ g (i*b) := by
    intro i
    induction i with
    | zero => intro; rw [Nat.pow_zero,Nat.one_mul,Nat.zero_mul]; omega
    | succ i ih =>
      intro c
      have k := ih (by omega)
      have z := mono (Nat.zero_le (i*b))
      have u : 2*g (i*b) ≤ g (i*b+b) + b*L := by
        let f := fun j ↦ g (i*b+j)
        have base : b*L ≤ f 0 := by unfold f; rw [Nat.add_zero]; omega
        apply twice (g:=f) base h (fun _ _ j ↦ mono (Nat.add_le_add_left j _))
        intro j q
        apply lt_of_not_ge
        intro a
        apply miss
        refine ⟨i*b+j,?_,a⟩
        have p := Nat.mul_le_mul_right b c
        rw [Nat.succ_mul] at p
        omega
      rw [Nat.pow_succ,Nat.mul_right_comm,Nat.succ_mul i b]
      omega
  have p := grow r le_rfl
  omega

/-- A scale with peak at least 2b(e+1) needs only logarithmically many windows. -/
theorem Chain.short_select (p : Chain δ Y b i h) (back : Return δ Y h R e)
    {r L : ℕ} (bpos : 0 < b) (hs : h ≤ s)
    (big : Y.card < 2^r * (peak δ Y s - b*(e+1))) (budget : s + r*b*R ≤ L) :
    ∃ t ≤ L, Chain δ Y b (i+1) t := by
  let g := fun j ↦ peak δ Y (s+j*R)
  have mono : Monotone g :=
    fun _ _ c ↦ peak_mono δ Y (Nat.add_le_add_left (Nat.mul_le_mul_right R c) s)
  have orig : g 0 = peak δ Y s := by simp [g]
  have large : g (r*b) < 2^r * (g 0 - b*(e+1)) := by
    rw [orig]
    exact (peak_cap ..).trans_lt big
  obtain ⟨j,c,pay⟩ := geometric bpos mono large
  have up := Nat.add_le_add_left (Nat.mul_le_mul_right R (show j+1 ≤ r*b from c)) s
  have pos : 0 < g 0 := by
    by_contra miss
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero] at large
    omega
  refine ⟨_,up.trans budget,.link p
    ⟨R,s+j*R,e,hs.trans (Nat.le_add_right ..),?_,back,?_,pos.trans_le (mono (Nat.zero_le (j+1)))⟩⟩
  · rw [Nat.succ_mul]; omega
  simp only [g,← Nat.add_assoc] at pay
  exact pay


end Cerny110
