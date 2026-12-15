/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Drop112
public import Account112

/-!
# Building two different words until their rank conditions contradict coverage
-/

@[expose] public section

noncomputable section

namespace Cerny112

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

def Low (δ : A → Q → Q) (P : Finset Q) (r s : ℕ) : Prop :=
  ∃ v : List A, v.length ≤ s ∧ ((out δ v).card ≤ r ∨ ¬ P ⊆ out δ v)

def High (δ : A → Q → Q) (P : Finset Q) (k t : ℕ) : Prop :=
  ∃ w : List A, w.length ≤ t ∧ k ≤ (forced δ P w).card

def CanMiss (δ : A → Q → Q) (P : Finset Q) := ∃ v : List A, ¬ P ⊆ out δ v

def Within (δ : A → Q → Q) (P : Finset Q) (B : ℝ) :=
  ∃ v : List A, (v.length:ℝ) ≤ B ∧ ¬ P ⊆ out δ v

theorem Low.advance (low : Low δ P (r+1) s) (possible : CanMiss δ P)
    (sz : n = size P) : Low δ P r (s+n) := by
  obtain ⟨v,d,b|c⟩ := low
  · obtain ⟨u,du,l⟩ := shrink possible (out δ v)
    refine ⟨v ++ u,by rw [List.length_append]; omega,?_⟩
    rw [out_append]
    exact l.elim (fun x ↦ Or.inr x) (fun x ↦ Or.inl (by omega))
  · exact ⟨v,by omega,Or.inr c⟩

/-- We may use the second word as a new first word when its rank is low.
Otherwise a short new left part increases its number of forced outputs. -/
theorem High.choose (high : High δ P k t) (sc : Root δ P)
    (kr : k ≤ r) (tick : j + (r+1) = size P + k) :
    Low δ P r t ∨ High δ P (k+1) (t+j) := by
  obtain ⟨w,d,c⟩ := high
  by_cases low : (out δ w).card ≤ r
  · exact Or.inl ⟨w,d,Or.inl low⟩
  right
  by_cases done : k+1 ≤ (forced δ P w).card
  · exact ⟨w,by omega,done⟩
  have bound := card_le_univ P
  unfold size at tick
  obtain ⟨v,dv,add⟩ := grow (w:=w) (j:=j) sc (by omega) (by omega)
  exact ⟨v ++ w,by rw [List.length_append];omega,by omega⟩

theorem finish (low : Low δ P r s) (high : High δ P k t) (strict : r < k)
    {B : ℝ} (cost : ((s+t:ℕ):ℝ) ≤ B) : Within δ P B := by
  obtain ⟨v,d,b|c⟩ := low
  · obtain ⟨w,dw,h⟩ := high
    obtain ⟨z,dz,no⟩ := cross (u:=v) (w:=w) (δ:=δ) (P:=P) (by omega)
    exact ⟨z,le_trans (by exact_mod_cast (show z.length ≤ s+t by omega)) cost,no⟩
  exact ⟨v,le_trans (by exact_mod_cast (show v.length ≤ s+t by omega)) cost,c⟩

theorem contest (sc : Root δ P) (possible : CanMiss δ P) (sz : n = size P)
    (g : ℕ) (pos : 0 < k) (left : Low δ P (k+g) s) (right : High δ P k t)
    (idx : j+g=n) (gap : s+b=t) (cap : b ≤ 2*n)
    (bill : (t:ℝ) ≤ tally n j b) : Within δ P (budget n) := by
  have pn : 0 < n := sz.symm ▸ size_pos P
  induction g generalizing k j b s t with
  | zero =>
    have jj : j=n := by omega
    subst j
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    exact finish (left.advance possible sz) right (by omega) (close pn gap cap bill)
  | succ g ih =>
    by_cases room : n ≤ b
    · have lo : Low δ P (k+g) (s+n) := left.advance possible sz
      exact ih (j:=j+1) (b:=b-n) pos lo right (by omega) (by omega) (by omega)
        (bill.trans (carry pn (by omega)))
    rcases right.choose (r:=k+g) (j:=j) sc (by omega) (by omega) with lo | hi
    · exact ih (j:=j+1) (b:=0) pos lo right (by omega) (by omega) (by omega)
        (bill.trans (carry pn (by omega)))
    · have l : Low δ P (k+1+g) s := by rwa [show k+1+g = k+(g+1) by omega]
      apply ih (j:=j+1) (b:=b+j) (by omega) l hi (by omega) (by omega) (by omega)
      rw [Nat.cast_add]
      exact (add_le_add_left bill _).trans (tick pn j b)

theorem root_bound (sc : Root δ P) (possible : CanMiss δ P) :
    Within δ P (budget (size P)) := by
  have bound := card_le_univ P
  have pos : 0 < P.card := by
    obtain ⟨v,h⟩ := possible
    obtain ⟨p,m,_⟩ := not_subset.mp h
    exact card_pos.mpr ⟨p,m⟩
  have lo : Low δ P (P.card + (Fintype.card Q - P.card)) 0 :=
    ⟨[],le_rfl,Or.inl ((card_le_univ _).trans (by omega))⟩
  have hi : High δ P P.card 0 := ⟨[],le_rfl,card_le_card (forced_root ..)⟩
  exact contest sc possible rfl _ pos lo hi (j:=1)
    (by unfold size;omega) (b:=0) rfl (Nat.zero_le _) (by simpa using tally_zero (size_pos P) 1)

#print axioms root_bound

end Cerny112

