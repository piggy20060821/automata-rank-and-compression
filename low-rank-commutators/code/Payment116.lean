/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Chain116

/-!
# From many unavoidable colours to actual rank costs
-/

@[expose] public section

noncomputable section

namespace Cerny116

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

/-- Every colouring with more than m colours loses a colour on a short image.
Only one colour has to disappear. The choice can depend on the colouring. -/
def Breaks (δ : A → Q → Q) (m L : ℕ) : Prop :=
  ∀ f : Q → Q, m < (univ.image f).card →
    ∃ u : List A, u.length ≤ L ∧ ((out δ u).image f).card < (univ.image f).card

theorem Exclude.breaks (E : Exclude δ k L) : Breaks δ (Fintype.card Q / (k+1)) L := by
  intro f big
  have narrow : ∃ x ∈ univ.image f, (univ.filter fun q ↦ f q = x).card ≤ k := by
    by_contra! wide
    have eq : (∑ x ∈ univ.image f, (univ.filter fun q ↦ f q = x).card) = Fintype.card Q := by
      simpa using sum_fiberwise_of_maps_to
        (g:=f) (t:=univ.image f) (fun q (mq : q ∈ univ) ↦ mem_image_of_mem f mq)
        (fun _ ↦ (1 : ℕ))
    have low := sum_le_sum (fun x mx ↦ show k+1 ≤ _ from wide x mx)
    rw [sum_const,smul_eq_mul,eq] at low
    exact (not_lt_of_ge low) ((Nat.div_lt_iff_lt_mul (by omega)).mp big)
  obtain ⟨x,mx,thin⟩ := narrow
  obtain ⟨u,c,h⟩ := E _ thin
  refine ⟨u,c,card_lt_card ⟨image_mono f (subset_univ _),?_⟩⟩
  intro sub
  obtain ⟨q,mq,e⟩ := mem_image.mp (sub mx)
  exact disjoint_left.mp h mq (mem_filter.mpr ⟨mem_univ _,e⟩)

variable {z₀ : List A} {p : ℕ → ℕ}

theorem Breaks.gap (E : Breaks δ m L) (P : Prices δ z₀ p)
    (h : i+m < Fintype.card Q) : p (i+1) ≤ p i + L := by
  by_cases rise : p i < p (i+1)
  · obtain ⟨w,c,_,e⟩ := P.stop rise
    obtain ⟨u,d,g⟩ := E (run δ w) (show m < (out δ w).card by omega)
    exact P.upgrade (v:=u++w) c e (by rw [out_append]; exact g)
      (by rw [List.length_append]; omega)
  omega

theorem gap_bound (P : Prices δ z₀ p) (sz : 0 < Fintype.card Q) :
    p (i+1) ≤ p i + (Fintype.card Q).choose 2 := by
  by_cases rise : p i < p (i+1)
  · obtain ⟨s,_⟩ := P.stage sz rise
    exact (P.standard sz i).trans (Nat.add_le_add_left (Nat.choose_le_choose 2 (by omega)) _)
  omega

/-- Ordered prices, including thresholds skipped by a rank jump. -/
theorem Breaks.bill (E : Breaks δ m L) (P : Prices δ z₀ p) (sz : 0 < Fintype.card Q)
    (i : ℕ) :
    p i ≤ min i (Fintype.card Q - m) * L + (i - (Fintype.card Q - m)) *
      (Fintype.card Q).choose 2 := by
  induction i with
  | zero =>
    have h := P.minimal 0 [] (.inr (by simpa using card_le_univ (out δ [])))
    simp at h
    simp [h]
  | succ i ih =>
    by_cases h : i + m < Fintype.card Q
    · have step := E.gap P h
      rw [min_eq_left (by omega),Nat.sub_eq_zero_of_le (by omega),zero_mul,add_zero] at ih
      rw [min_eq_left (by omega),Nat.sub_eq_zero_of_le (by omega),zero_mul,add_zero,Nat.succ_mul]
      omega
    · have step := gap_bound (i:=i) P sz
      rw [min_eq_right (by omega)] at ih
      rw [min_eq_right (by omega),
        show i+1-(Fintype.card Q - m) = i-(Fintype.card Q - m)+1 by omega,
        Nat.succ_mul]
      omega

theorem Breaks.pay (E : Breaks δ m L) (sz : 0 < Fintype.card Q) (v : List A) :
    ∃ w : List A, (out δ w).card ≤ (out δ v).card ∧
      w.length ≤ (Fintype.card Q - max (out δ v).card m)*L +
        (min m (Fintype.card Q) - (out δ v).card) * (Fintype.card Q).choose 2 := by
  obtain ⟨p,P⟩ := get_prices δ v
  have s := card_le_univ (out δ v)
  obtain ⟨w,c,h⟩ := P.witness (Fintype.card Q - (out δ v).card)
  refine ⟨w,by unfold reaches at h; omega,?_⟩
  have u := E.bill P sz (Fintype.card Q - (out δ v).card)
  rw [show min (Fintype.card Q - (out δ v).card) (Fintype.card Q - m) =
        Fintype.card Q - max (out δ v).card m by omega,
      show Fintype.card Q - (out δ v).card - (Fintype.card Q - m) =
        min m (Fintype.card Q) - (out δ v).card by omega] at u
  exact c.le.trans u

#print axioms Breaks.pay

end Cerny116
