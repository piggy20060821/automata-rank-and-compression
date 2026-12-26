/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Star154

/-!
# A uniform test that prices every step above one third of the states
-/

@[expose] public section

noncomputable section

namespace Cerny154

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny114 Cerny116

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E R : Finset Q} {x y z a b c : Q} {u v w p : List A} {l : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ}
    {P : Q → Q → Prop} {π : ℕ → ℕ} {i : ℕ}
    {𝒞 : Finset Q → Prop}

/-- A diagonal need not concern either endpoint of the given pair. -/
def Fast (δ : A → Q → Q) (J d : ℕ) : Prop :=
  ∀ x y, x ≠ y → Required δ {x,y} J →
    ∃ z, Clash δ (fun U ↦ Required δ U J) d z z

theorem routing_fast (r : Routing δ L) (tiny : 2*(out δ u).card < Fintype.card Q)
    (J : ℕ) : Fast δ J (timeToLoop (Fintype.card Q) L) := by
  intro x y _ p
  exact r.loop (𝒞:=fun U ↦ Required δ U J) p tiny

structure Budget (n s t J d : ℕ) : Prop where
  ps : 3 ≤ s
  big : boost s s ≤ n
  pt : s ≤ t
  late : Cerny153.limitN t ≤ n
  time : n^2/s + n^2/boost s s ≤ J
  cost : n^2/t + (n - 1) + d ≤ n^2/boost s s

theorem Budget.smaller (b : Budget n s t J d) : n^2/t ≤ J := by
  have i := b.ps
  exact (Nat.div_le_div_left b.pt (by omega : 0 < s)).trans
    ((Nat.le_add_right ..).trans b.time)

theorem Budget.gap (b : Budget (Fintype.card Q) s t J d)
    (sc : TransitiveAction δ) (f : Fast δ J d) (pr : Prices δ u π)
    (stage : i + Fintype.card Q / 3 < Fintype.card Q) : π (i+1) ≤ π i + J := by
  by_contra! rise
  obtain ⟨w,paid,more,e⟩ := pr.stop (i:=i) (by omega)
  have a := b.ps
  have size : Fintype.card Q ≤ s*(out δ w).card :=
    (show Fintype.card Q ≤ 3*(out δ w).card by omega).trans (Nat.mul_le_mul_right _ a)
  have r (x : Q) (m : x ∈ out δ w) : 3 ≤ (univ.filter (fun z ↦ run δ w z = x)).card := by
    let S := univ.filter (fun z ↦ run δ w z = x)
    have req : Required δ S J := by
      intro v l
      obtain ⟨q,j,i⟩ := Cerny152.gap_meets pr rise paid e l m
      obtain ⟨z,rfl⟩ := in_range.mp j
      exact ⟨z,mem_filter.mpr ⟨mem_univ _,i⟩⟩
    have h : 2 ≤ S.card := by
      by_contra! lo
      obtain ⟨q,mq⟩ := req [] (Nat.zero_le _)
      obtain ⟨v,l,tgt⟩ := may_omit sc ((by decide : 1 ≤ 3).trans (b.ps.trans b.pt))
        b.late (size.trans (Nat.mul_le_mul_right _ b.pt))
        ((Cerny152.gap_hard pr rise paid e).down b.smaller) more (run δ [] q)
      obtain ⟨z,p⟩ := req v (l.trans b.smaller)
      exact tgt (in_range.mpr ⟨z,card_le_one.mp (by omega : S.card ≤ 1) _ p _ mq⟩)
    change 3 ≤ S.card
    by_contra! l
    obtain ⟨y,z,ne,k⟩ := card_eq_two.mp (show S.card = 2 by omega)
    obtain ⟨q,g⟩ := f y z ne (k ▸ req)
    exact l.not_ge (gap_triple sc (by omega : 1 ≤ s) b.big b.pt b.late pr rise paid e more
      size b.time b.cost req g)
  have c := sum_le_sum r
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at c
  have h := c.trans (card_filter_le ..)
  rw [card_univ] at h
  omega

theorem Budget.price (b : Budget (Fintype.card Q) s t J d)
    (sc : TransitiveAction δ) (f : Fast δ J d) (pr : Prices δ u π)
    (stage : i + Fintype.card Q / 3 ≤ Fintype.card Q) : π i ≤ i*J := by
  induction i with
  | zero =>
    have h := pr.minimal 0 [] (.inr (by simpa using card_le_univ (out δ [])))
    simpa using h
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (b.gap sc f pr (by omega)).trans (Nat.add_le_add_right (ih (by omega)) _)

theorem third (b : Budget (Fintype.card Q) s t J d)
    (sc : TransitiveAction δ) (f : Fast δ J d) (u : List A) :
    ∃ w : List A, w.length ≤ (Fintype.card Q - Fintype.card Q/3)*J ∧
      (out δ w).card ≤ max (out δ u).card (Fintype.card Q/3) := by
  let n := Fintype.card Q
  obtain ⟨p,P⟩ := get_prices δ u
  obtain ⟨w,m,e⟩ := P.witness (n-n/3)
  refine ⟨w,m.le.trans (b.price sc f P (by change n-n/3+n/3 ≤ n;omega)),?_⟩
  unfold reaches at e
  unfold n at *
  omega

#print axioms third
#print axioms routing_fast

end Cerny154
