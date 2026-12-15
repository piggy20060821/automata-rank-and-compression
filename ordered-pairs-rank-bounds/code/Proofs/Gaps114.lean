/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Thresholds114

/-!
# A single cutoff for the cheap gaps, including unavoidable states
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

/-- Stop at the first large gap, if one occurs. -/
theorem stop_at (p : ℕ → ℕ) (before : c ≤ a) (t : ℕ) :
    ∃ h, c ≤ h ∧ h ≤ a ∧ p h ≤ p c + (h-c)*t ∧
      (h = a ∨ p h + t < p (h+1)) := by
  by_contra! fail
  have step (j : ℕ) (start : c ≤ j) (fin : j ≤ a) : p j ≤ p c + (j-c)*t := by
    induction j, start using Nat.le_induction with
    | base => simp
    | succ j ge ih =>
      have price := ih (by omega)
      have d := fail j ge (by omega) price
      have pay : p (j+1) ≤ p j + t := d.2
      rw [show j+1-c = j-c+1 by omega,Nat.succ_mul]
      omega
  exact (fail a before le_rfl (step a before le_rfl)).1 rfl

/-- The Szykuła avoid-or-compress argument at a genuine plateau.
The premise only concerns the position h, which need not be optimal for
the later deficiency i. -/
theorem Prices.cheaper (P : Prices δ z' p) (sc : TransitiveAction δ)
    (large : p h + (2*a+1) < p (h+1)) (lt : i<a) (small : 2*a ≤ Fintype.card Q) :
    p (i+1) ≤ p i + (p h + Fintype.card Q+1) := by
  classical
  by_cases lo : p (i+1) ≤ p i
  · omega
  obtain ⟨w,c,l,r⟩ := P.stop (lt_of_not_ge lo)
  let S := singles δ w
  have cap : Fintype.card Q-S.card ≤ 2*i := by
    have k := source_count δ w
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at k
    unfold S
    omega
  have ne : S.Nonempty := card_pos.mp (by omega)
  by_cases no : ∃ z, ¬S ⊆ out δ z
  · obtain ⟨f,d,_,hf⟩ := P.stop (i:=h) (by omega)
    obtain ⟨u,hc,choice⟩ := Cerny112.shrink no (out δ f)
    unfold Cerny112.size at hc
    have q : u.length ≤ 2*a+1 := by omega
    rcases choice with miss|lost
    · rw [← out_append] at miss
      apply P.upgrade c r (marked_miss (w:=f++u) miss)
      simp only [List.length_append]
      omega
    have t := P.upgrade (v:=f++u) d hf (by rwa [out_append])
      (L:=2*a+1) (by rw [List.length_append]; omega)
    omega
  obtain ⟨x,mx⟩ := ne
  have required : ∀ v, x ∈ out δ v :=
    fun v ↦ (by_contradiction fun a ↦ no ⟨v,fun sub ↦ a (sub mx)⟩)
  have t := P.required sc required i
  omega

theorem Prices.gate (P : Prices δ z' p) (sc : TransitiveAction δ)
    (atC : p c ≤ l) (h : c ≤ a) (limit : 2*a ≤ Fintype.card Q) :
    ∃ t : ℕ, c+t ≤ a ∧
      p (c+t) ≤ l + Fintype.card Q*(Fintype.card Q+1) ∧
      ∀ i, c+t ≤ i → i<a →
        p (i+1) ≤ p i + (2*a*t + (l + 2*Fintype.card Q + 1)) := by
  obtain ⟨s,cs,sa,paid,test⟩ := stop_at p h (2*a+1)
  have sub : s-c ≤ Fintype.card Q := by omega
  have cost := Nat.mul_le_mul sub (show 2*a+1 ≤ Fintype.card Q+1 by omega)
  refine ⟨s-c,by omega,by rw [Nat.add_sub_of_le cs]; omega,?_⟩
  intro i si lt
  rcases test with top|gap
  · omega
  have u := P.cheaper sc gap lt limit
  rw [Nat.mul_succ,Nat.mul_comm (s-c)] at paid
  omega

#print axioms Prices.gate

end Cerny114
