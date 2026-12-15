/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Errors117

/-!
# Choose endpoint colours so a large set of pivots has a small total error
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

private theorem constant {s b w p : ℕ}
    (hd : d=256*h) (dk : d≤k)
    (bad : d*b ≤ s * (2*((8*h*k+6*(h*h)) + d*h)))
    (white : d*d*w ≤ s * ((8*h*k+6*(h*h)) + 2*d*h))
    (black : d*d*p ≤ s * (2*(h*h)+2*d*h)) :
    8*d*d*(b+d*w+k*p) ≤ s*(d*d*k) := by
  have c1 := Nat.mul_le_mul_left d bad
  have c2 := Nat.mul_le_mul_left d white
  have c3 := Nat.mul_le_mul_left k black
  have q := Nat.mul_le_mul_left (s*h*h) dk
  subst d
  linarith only [c1,c2,c3,q,Nat.zero_le (s*h*h*h)]

theorem Slice.total (H : Slice E N K C I Y L R k h) (mi : i ∈ I)
    (hp : 0<h) (hd : d=256*h) (dk : d≤k) :
    8*d*d * (∑ g : Paint Q d, errorCost E N C I Y L R k g i) ≤
      Fintype.card (Paint Q d) * (d*d*k) := by
  let B := inside E (earlier I i) (C i)
  let A := positive E (earlier I i) (C i)
  have sub : A ⊆ B := by
    intro j m
    obtain ⟨f,e⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨f,.inl e⟩
  have b := (H.mark_price mi (Subset.refl B) d).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (H.old_charge mi hp) _))
  have a := (H.mark_price mi sub d).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (H.prior_pos i mi) _))
  simp only [errorCost,sum_add_distrib,← mul_sum]
  exact constant hd dk (H.penalty mi d) b a

structure Clean (E : ℕ → Finset Q) (N : ℕ → Q → Finset Q)
    (C : ℕ → Finset Q) (I : Finset ℕ) (Y : Finset Q) (L R : ℕ → Q)
    (k : ℕ) (g : Paint Q d) (i : ℕ) : Prop where
  wrong : 4*penalties Y (N i) (C i) g (L i) (R i) ≤ k
  budget : d*(bins (inside E (earlier I i) (C i)) L R g i).card ≤ k
  fresh : (bins (positive E (earlier I i) (C i)) L R g i).card = 0

theorem Slice.first (H : Slice E N K C I Y L R k h)
    (hp : 0<h) (hd : d=256*h) (dk : d≤k) :
    ∃ g : Paint Q d, ∃ J ⊆ I, I.card ≤ 2*J.card ∧
      ∀ i ∈ J, Clean E N C I Y L R k g i := by
  have hd' : 0<d := by omega
  have kp : 0<k := by omega
  have : Nonempty (Fin d) := ⟨⟨0,hd'⟩⟩
  obtain ⟨g,J,b,c,p⟩ := choose_half (Ω:=Paint Q d) I (errorCost E N C I Y L R k)
    (8*d*d) (d*d*k) (fun _ mi ↦ H.total mi hp hd dk)
  refine ⟨g,J,b,c,?_⟩
  intro i mi
  have q : 4*errorCost E N C I Y L R k g i ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*d*d by positivity)
    linarith only [p i mi]
  unfold errorCost at q
  refine ⟨by omega,by omega,?_⟩
  by_contra n
  have u := Nat.mul_le_mul_left k (Nat.pos_of_ne_zero n)
  omega

end Cerny117
