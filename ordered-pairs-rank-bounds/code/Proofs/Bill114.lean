/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Plan114
public import Gaps114

/-!
# Passing from integral words and pair counts to rational prices
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

variable {z' : List A} {p : ℕ → ℕ} {a c : ℕ}

/-- Prices indexed by the rank still allowed, as opposed to deficiency. -/
def fee (n : ℕ) (p : ℕ → ℕ) (b : ℕ) : ℚ := p (n-b)

/-- A common error term. -/
def loss (n l j k : ℕ) : ℕ :=
  10*k*n+5*n+2+(2*l+n)*(j+1)+l

theorem fee_eq (p : ℕ → ℕ) (bp : 0 < b) (le : b ≤ n) :
    step (fee n p) b = (p (n-b+1) : ℚ) - p (n-b) := by
  simp [step,fee,show n-(b-1) = n-b+1 by omega]

theorem choose_formula (i : ℕ) :
    (↑((i+2).choose 2) : ℚ) = ((i:ℚ)+1)*(i+2)/2 := by
  induction i with
  | zero => norm_num [Nat.choose]
  | succ i ih =>
    rw [show i.succ+2=(i+2).succ by omega,Nat.choose_succ_succ (i+2) 1,
        Nat.choose_one_right,Nat.cast_add,ih]
    push_cast
    ring

theorem Prices.ordinary (P : Prices δ z' p) (sz : 0 < Fintype.card Q)
    (bp : 0 < b) (le : b ≤ Fintype.card Q) (j k l : ℕ) :
    step (fee (Fintype.card Q) p) b ≤
      ((Fintype.card Q:ℚ)-b)^2/2 + loss (Fintype.card Q) l j k := by
  rw [fee_eq _ bp le]
  have est := Nat.cast_le (α:=ℚ) |>.mpr (P.standard sz (Fintype.card Q-b))
  rw [Nat.cast_add,choose_formula,Nat.cast_sub le] at est
  have h : 5*Fintype.card Q+2 ≤ loss (Fintype.card Q) l j k := by unfold loss; omega
  have u := Nat.cast_le (α:=ℚ) |>.mpr h
  push_cast at u
  linarith [Nat.cast_nonneg (α:=ℚ) b, Nat.cast_nonneg (α:=ℚ) (Fintype.card Q)]

theorem round_up (b r : ℕ) (le : b ≤ r) {x : ℚ} (pos : 0 ≤ x)
    (bound : (↑(r-2*b : ℕ):ℚ)*(r-b : ℚ) ≤ 2*x*x) :
    ∃ d : ℕ, (d:ℚ) ≤ x + 1 ∧ (r-2*b)*(r-b) ≤ 2*d*d := by
  let d := ⌊x⌋₊+1
  have ge : x ≤ (d:ℚ) := by simpa [d] using (Nat.lt_floor_add_one x).le
  have dl : (d:ℚ) ≤ x+1 := by simpa [d] using Nat.floor_le pos
  refine ⟨d,dl,?_⟩
  apply Nat.cast_le (α:=ℚ) |>.mp
  rw [Nat.cast_mul,Nat.cast_sub le,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact bound.trans (mul_le_mul (by linarith) ge pos (by positivity))

theorem Prices.stage_at (P : Prices δ z' p) (sz : 0 < Fintype.card Q)
    (bp : 0 < b) (le : b ≤ Fintype.card Q)
    (pos : 0 < step (fee (Fintype.card Q) p) b) :
    2 ≤ b ∧ ∃ L T E, Trail δ b L T E ∧ step (fee (Fintype.card Q) p) b ≤ L := by
  rw [fee_eq _ bp le] at pos ⊢
  obtain ⟨g,L,T,E,H,c⟩ := P.stage sz (Nat.cast_lt.mp (sub_pos.mp pos))
  rw [Nat.sub_sub_self le] at g H
  have z := Nat.cast_le (α:=ℚ) |>.mpr c
  rw [Nat.cast_add] at z
  exact ⟨g,L,T,E,H,by linarith⟩

private theorem pay_discount {x : ℚ} (le : b ≤ r) (rn : r ≤ n) (rounding : (d:ℚ) ≤ x+1)
    (cost : L + (r-b+2).choose 2 ≤ (n-b+2).choose 2 + (r*d+5*k*n+(2*l+n)*(j+1))) :
    (L:ℚ) ≤ ((n:ℚ)-b)^2/2 - ((r:ℚ)-b)^2/2 + r*x + loss n l j k := by
  have q := Nat.cast_le (α:=ℚ) |>.mpr cost
  rw [Nat.cast_add,Nat.cast_add,choose_formula,choose_formula,Nat.cast_sub le,
    Nat.cast_sub (le.trans rn)] at q
  have rest : 5*k*n+(2*l+n)*(j+1)+5*n ≤ loss n l j k := by unfold loss; nlinarith
  have a := Nat.cast_le (α:=ℚ) |>.mpr rest
  have b' := mul_le_mul_of_nonneg_left rounding (Nat.cast_nonneg (α:=ℚ) r)
  push_cast at q a
  linarith only [a,b',q,Nat.cast_nonneg (α:=ℚ) r,Nat.cast_nonneg (α:=ℚ) n]

theorem Prices.better (P : Prices δ z' p) (H : Stable δ v e)
    (sz : 0 < Fintype.card Q) (enough : Fintype.card Q ≤ j*(e+1))
    (error : (e+1)*Fintype.card Q ≤ k*k) (ok : e+1 ≤ k)
    (bp : 0 < b) (le : b ≤ (out δ v).card) (x : ℚ) (hx : 0 ≤ x)
    (target : (↑((out δ v).card-2*b : ℕ):ℚ)*((out δ v).card-b : ℚ) ≤ 2*x*x) :
    step (fee (Fintype.card Q) p) b ≤
      ((Fintype.card Q:ℚ)-b)^2/2 - (((out δ v).card:ℚ)-b)^2/2 + (out δ v).card*x +
        loss (Fintype.card Q) v.length j k := by
  have sub := card_le_univ (out δ v)
  rcases le_or_gt (step (fee (Fintype.card Q) p) b) 0 with early|grow
  · have bq := Nat.cast_le (α:=ℚ) |>.mpr le
    have rq := Nat.cast_le (α:=ℚ) |>.mpr sub
    have d := (sq_le_sq₀ (sub_nonneg.mpr bq) (sub_nonneg.mpr (bq.trans rq))).mpr
      (by linarith)
    exact early.trans (add_nonneg (add_nonneg (by linarith) (by positivity)) (by positivity))
  obtain ⟨big,L,T,E,G,c⟩ := P.stage_at sz bp (le.trans sub) grow
  obtain ⟨d,dl,h⟩ := round_up b _ le hx target
  exact c.trans (pay_discount le sub dl (H.discount G sz enough error ok big le h))

theorem Prices.ceiling (P : Prices δ z' p) (H : Stable δ v e)
    (sz : 0 < Fintype.card Q) (enough : Fintype.card Q ≤ j*(e+1))
    (error : (e+1)*Fintype.card Q ≤ k*k) (ok : e+1 ≤ k)
    (bp : 0 < b) (le : b ≤ (out δ v).card) (large : (out δ v).card+2*k ≤ 2*b) :
    step (fee (Fintype.card Q) p) b ≤
      ((Fintype.card Q:ℚ)-(out δ v).card)^2 + loss (Fintype.card Q) v.length j k := by
  have sub := card_le_univ (out δ v)
  rcases le_or_gt (step (fee (Fintype.card Q) p) b) 0 with early|grow
  · exact early.trans (by positivity)
  obtain ⟨_,L,T,E,G,c⟩ := P.stage_at sz bp (le.trans sub) grow
  have t := H.cap G sz enough error ok large
  have pay : L ≤ (Fintype.card Q-(out δ v).card)^2 + loss (Fintype.card Q) v.length j k := by
    unfold width at t
    unfold loss
    nlinarith
  have cost := Nat.cast_le (α:=ℚ) |>.mpr pay
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_sub sub] at cost
  exact c.trans cost

theorem Prices.plan (P : Prices δ z' p) (H : Stable δ v e)
    (sz : 0 < Fintype.card Q) (enough : Fintype.card Q ≤ j*(e+1))
    (error : (e+1)*Fintype.card Q ≤ k*k) (ok : e+1 ≤ k) :
    Plan (Fintype.card Q) (out δ v).card k (loss (Fintype.card Q) v.length j k)
      (fee (Fintype.card Q) p) := by
  have sub := card_le_univ (out δ v)
  have start := P.at_word v
  have small : v.length + 2*Fintype.card Q + 1 ≤ loss (Fintype.card Q) v.length j k := by
    unfold loss
    omega
  refine ⟨sz,sub,Nat.cast_le.mpr (start.trans (by omega)),Nat.cast_le.mpr (by omega),
    ?_,fun _ bp le ↦ P.ordinary sz bp (le.trans sub) j k v.length,
    fun _ bp le ↦ P.better H sz enough error ok bp le,
    fun _ bp le ↦ P.ceiling H sz enough error ok bp le,?_⟩
  · rw [← Nat.cast_mul]
    apply Nat.cast_le.mpr
    unfold loss
    nlinarith
  intro a h ha
  obtain ⟨t,ht,early,all⟩ := P.gate H.sc start h ha
  refine ⟨t,ht,?_,?_⟩
  · unfold fee
    rw [show Fintype.card Q-((out δ v).card-t) = Fintype.card Q-(out δ v).card+t by omega,
        ← Nat.cast_pow,← Nat.cast_add]
    apply Nat.cast_le.mpr
    nlinarith
  intro b l h'
  have s := all (Fintype.card Q-b) (by omega) (by omega)
  have p' := s.trans (Nat.add_le_add_left (Nat.add_le_add_left small _) _)
  have d := Nat.cast_le (α:=ℚ) |>.mpr p'
  rw [fee_eq _ (by omega) (by omega)]
  push_cast at d
  linarith

#print axioms Prices.plan

end Cerny114
