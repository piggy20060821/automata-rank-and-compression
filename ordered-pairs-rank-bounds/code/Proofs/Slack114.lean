/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Labels114

/-!
# How much of the previous graph can stay inside the two sides
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

theorem Calm.long (g : Calm δ v e t) : v.length ≤ t := by
  have h := g.1
  unfold width at h
  omega

theorem Stable.tally (P : Stable δ v e) (h : Hard δ X t) (time : Calm δ v e t) :
    X.card * peak δ (out δ v) t ≤
      links δ t (label δ v X) (out δ v \ label δ v X) + (3*e+1)*Fintype.card Q := by
  let C := label δ v X
  let U := out δ v \ C
  let K := peak δ (out δ v) t
  have z : C.card*K ≤ links δ t C U + C.card*(2*e+1) := by
    have inc : (∑ _ ∈ C, K) ≤ ∑ x ∈ C, ((near δ U t x).card + (2*e+1)) :=
      sum_le_sum fun _ m ↦ P.cross_one h time m
    simpa [sum_add_distrib,links] using inc
  have inc : X.card*K ≤ C.card*K+e*K := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (P.label_size time.long h)
  have first := Nat.mul_le_mul_left e (show K ≤ Fintype.card Q from
    (peak_cap ..).trans (card_le_univ _))
  have second := Nat.mul_le_mul_right (2*e+1) (card_le_univ C)
  change _ ≤ links δ t C U + _
  change X.card*K ≤ _
  nlinarith

theorem Stable.limit (P : Stable δ v e) (h : Hard δ X t) (time : Calm δ v e t)
    (live : (label δ v X).Nonempty) :
    peak δ (out δ v) t ≤ (out δ v).card-X.card+(3*e+1) := by
  obtain ⟨x,hx⟩ := live
  have cross := (P.cross_one h time hx).trans
    (Nat.add_le_add_right (card_le_card (near_sub ..)) _)
  have cap := card_sdiff_add_card_eq_card (label_sub δ v X)
  have low := P.label_size time.long h
  omega

theorem Stable.slack (P : Stable δ v e) (G : Trail δ b L T' E)
    (tl : t < L) (time : Calm δ v e t) (present : E t ⊆ out δ v)
    (past : J ⊆ range t) (ground : ∀ i ∈ J, E i ⊆ out δ v) :
    2*(inside E J (label δ v (T' t))).card ≤
      ((out δ v).card-2*b)*((out δ v).card-b) + 9*(e+1)*Fintype.card Q := by
  let Y := out δ v
  let C := label δ v (T' t)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (E t).card by rw [G.pair t tl]; omega)
  have act : C.Nonempty := ⟨x,label_mem (G.live t tl hx) (present hx)⟩
  let K := peak δ Y t
  have low : b*K ≤ links δ t C (Y \ C) + (3*e+1)*Fintype.card Q := by
    have q := P.tally (G.hard t tl) time
    rwa [G.size t tl] at q
  have high : 2*(inside E J C).card + 2*links δ t C (Y \ C) ≤ Y.card*K :=
    G.mono_edges tl.le past (label_sub ..) ground
  have upper : K ≤ Y.card-b+(3*e+1) := by
    have q := P.limit (G.hard t tl) time act
    rwa [G.size t tl] at q
  have a := Nat.mul_le_mul_right K (show Y.card ≤ Y.card-2*b+2*b by omega)
  have b' := Nat.mul_le_mul_left (Y.card-2*b) upper
  have e' := Nat.mul_le_mul_right (3*e+1)
    (show Y.card-2*b ≤ Fintype.card Q from (Nat.sub_le ..).trans (card_le_univ _))
  change 2*(inside E J C).card ≤ (Y.card-2*b)*(Y.card-b) + _
  nlinarith

/-- A larger live set gives a second cap on the peak, with a narrow
loss allowance paid separately from the leading term. -/
theorem Stable.small_peak (P : Stable δ v e) (h : Hard δ X t) (time : Calm δ v e t)
    (positive : 0 < k) (budget : (e+1)*Fintype.card Q ≤ k*k)
    (large : (out δ v).card+2*k ≤ 2*X.card) :
    peak δ (out δ v) t ≤ 3*k := by
  have total := links_total (label_sub δ v X) δ t
  have tally := P.tally h time
  have mul := Nat.mul_le_mul_right (peak δ (out δ v) t) large
  apply Nat.le_of_mul_le_mul_left _ positive
  nlinarith

#print axioms Stable.slack

end Cerny114
