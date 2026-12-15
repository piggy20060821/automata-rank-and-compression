/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Channel117

/-!
# Summation over all colour choices, with both copies of the board charged
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d m n D : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}
    {L R : ℕ → Q}
    {G : Paint Q d} {f : Q → Fin n} {B : Fin d × Fin d} {D' : Fin n × Fin n}
    {Xl Xr : ℕ → Q}

theorem board_sum (Y : Finset Q) (f : Q → Fin n) :
    (∑ c : Fin n × Fin n, (board Y f c).card) ≤ 2*n*Y.card := by
  have count : (∑ a, (fibre Y f a).card) = Y.card := by
    simp [fibre,sum_card_fiberwise_eq_card_filter]
  apply le_trans (b:=∑ c : Fin n × Fin n, ((fibre Y f c.1).card+(fibre Y f c.2).card))
  · apply sum_le_sum
    intro c _
    unfold board
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    count,← mul_sum]
  exact le_of_eq (by ring)

/-- The identity counts i as many times as there are available pairs of
representative colours. Its endpoint bin is fixed. -/
theorem choices {A B : Type*} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]
    (J : Finset ℕ) (opts : ℕ → Finset A) (col : ℕ → B) :
    (∑ a, ∑ b, ((J.filter (fun i ↦ a ∈ opts i)).filter (fun i ↦ col i=b)).card) =
      ∑ i ∈ J, (opts i).card := by
  simp only [sum_card_fiberwise_eq_card_filter,mem_univ,filter_true]
  simp_rw [card_filter]
  rw [sum_comm]
  simp

theorem Slice.channels (H : Slice E N K C I Y L R k h)
    (sub : J ⊆ I) (clean : ∀ i ∈ J, Clean E N C I Y L R k G i)
    (f : Q → Fin n) (pd : 0<d) (cap : k ≤ d*(p*p)) :
    (∑ i ∈ J, (menu Y (N i) (C i) G f (L i) (R i)).card) ≤
      d*d*(p+2)*(2*n*Y.card) := by
  let A := fun i ↦ menu Y (N i) (C i) G f (L i) (R i)
  let T := tag L R G
  rw [← choices J A T]
  apply le_trans (b:=∑ c : Fin n × Fin n, ∑ _ : Fin d × Fin d, (p+2)*(board Y f c).card)
  · apply sum_le_sum
    intro c _
    apply sum_le_sum
    intro b _
    let U := (J.filter (fun i ↦ c ∈ A i)).filter (fun i ↦ T i=b)
    have inc : U ⊆ J := (filter_subset ..).trans (filter_subset ..)
    have W : Channel E N K C I U Y L R k h G f b c :=
      ⟨H,inc.trans sub,fun i m ↦ clean _ (inc m),fun _ m ↦ (mem_filter.mp m).2,
        fun _ m ↦ (mem_filter.mp (mem_filter.mp m).1).2⟩
    exact W.count pd cap
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum]
  rw [← mul_assoc (d*d) (p+2)]
  exact Nat.mul_le_mul_left _ (board_sum Y f)

theorem Slice.sampled [Fintype Q] (H : Slice E N K C I Y L R k h)
    (hp : 0<h) (hd : d=256*h) (dk : d≤k) (cap : k ≤ d*(p*p)) :
    k*I.card ≤ 2048*(p+2)*d*d*Y.card := by
  have pd : 0<d := by omega
  obtain ⟨G,f,J,sub,q,t⟩ := H.options hp hd dk
  have total := H.channels sub (fun i mi ↦ (t i mi).1) f pd cap
  have low : J.card*(k*k) ≤
      16*(∑ i ∈ J, (menu Y (N i) (C i) G f (L i) (R i)).card) := by
    rw [mul_sum]
    apply le_trans (b:=∑ _ ∈ J, k*k)
    · simp
    exact sum_le_sum fun i m ↦ (t i m).2
  have a := low.trans (Nat.mul_le_mul_left 16 total)
  have b := Nat.mul_le_mul_right (k*k) q
  apply Nat.le_of_mul_le_mul_left _ (show 0<k by omega)
  linarith only [a,b]

theorem Slice.scale [Fintype Q] (H : Slice E N K C I Y L R k h)
    (hp : 0<h) (hd : d=256*h) (pk : k = d*(p*p)) (pp : 0<p) :
    p*I.card ≤ 6144*d*Y.card := by
  have pd : 0<d := by omega
  have dk : d≤k := by
    rw [pk]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos pp pp)
  have w := H.sampled hp hd dk pk.le
  have q := Nat.mul_le_mul_right (d*d*Y.card) (show p+2 ≤ 3*p by omega)
  rw [pk] at w
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pd pp)
  linarith only [w,q]

#print axioms Slice.scale

end Cerny117
