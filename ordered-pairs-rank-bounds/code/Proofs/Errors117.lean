/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Slice117

/-!
# Cost of the two kinds of errors in each pair of endpoint colours
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d m n D : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}
    {L R : ℕ → Q}

/-- Monochromatic target incidences at the sources in one endpoint colour.
All these target colours will be excluded in the second colouring. -/
def wrong (Y : Finset Q) (M : Q → Finset Q) (S : Finset Q) (f : Q → Fin d) (x : Q) :=
  ∑ u ∈ cell Y f x, (same M S u).card

def penalties (Y : Finset Q) (M : Q → Finset Q) (S : Finset Q) (g : Paint Q d) (x y : Q) :=
  wrong Y M S g.1 x + wrong Y M S g.2 y

theorem Slice.penalty (H : Slice E N K C I Y L R k h) (mi : i ∈ I) (d : ℕ) :
    d * (∑ g : Paint Q d, penalties Y (N i) (C i) g (L i) (R i)) ≤
      Fintype.card (Paint Q d) * (2*((8*h*k+6*(h*h)) + d*h)) := by
  have b (x : Q) (hx : x ∈ E i) :
      d * (∑ f : Q → Fin d, wrong Y (N i) (C i) f x) ≤
      Fintype.card (Q → Fin d) * (8*h*k+6*(h*h) + d*h) :=
    (cell_sum Y x (fun u ↦ (same (N i) (C i) u).card) d).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add (H.mono_le mi)
        (Nat.mul_le_mul_left _ (H.few mi hx))))
  have left := Nat.mul_le_mul_left (Fintype.card (Q → Fin d)) (b _ (H.left mi))
  have right := Nat.mul_le_mul_left (Fintype.card (Q → Fin d)) (b _ (H.right mi))
  rw [Fintype.sum_prod_type,Fintype.card_prod]
  simp only [penalties,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  nlinarith only [left,right]

theorem Slice.mark_price (H : Slice E N K C I Y L R k h) (mi : i ∈ I)
    (old : J ⊆ inside E (earlier I i) (C i)) (d : ℕ) :
    d*d * (∑ g : Paint Q d, (bins J L R g i).card) ≤
      Fintype.card (Paint Q d) * (J.card + 2*d*h) := by
  have s (j : ℕ) (mj : j ∈ J) : j ∈ I :=
    (mem_filter.mp (mem_filter.mp (old mj)).1).1
  have sep (j : ℕ) (mj : j ∈ J) (c : L i=L j ∧ R i=R j) : False := by
    have l : j<i := (mem_filter.mp (mem_filter.mp (old mj)).1).2
    have same := H.chain.simple i mi j (s j mj)
      (by rw [H.ends _ mi,H.ends j (s j mj),c.1,c.2])
    omega
  apply (bins_sum sep d).trans
  apply Nat.mul_le_mul_left
  have part (A : ℕ → Q) (q : ∀ j ∈ I, A j ∈ E j) :
      (J.filter (fun j ↦ A j = A i)).card ≤ h := by
    apply le_trans _ (H.sharing mi (q _ mi) old)
    apply card_le_card
    intro j m
    obtain ⟨mj,eq⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mj,eq ▸ q j (s _ mj)⟩
  have a := Nat.mul_le_mul_left d (part L (fun _ m ↦ H.left m))
  have b := Nat.mul_le_mul_left d (part R (fun _ m ↦ H.right m))
  nlinarith only [a,b]

def errorCost (E : ℕ → Finset Q) (N : ℕ → Q → Finset Q) (C : ℕ → Finset Q)
    (I : Finset ℕ) (Y : Finset Q) (L R : ℕ → Q) (k : ℕ) (g : Paint Q d) (i : ℕ) :=
  penalties Y (N i) (C i) g (L i) (R i) +
    d*(bins (inside E (earlier I i) (C i)) L R g i).card +
    k*(bins (positive E (earlier I i) (C i)) L R g i).card

end Cerny117
