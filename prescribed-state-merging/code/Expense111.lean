/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Profit111

/-!
# A compress-with-another bound using a priced family of one-state paths
-/

@[expose] public section

noncomputable section

namespace Cerny111

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}


open Cerny110

variable {P S T : Finset Q} {p : Q} {β : A → Q → Q}

variable [Fintype Q]

/-- A root-to-state itinerary, one word for each state, also works without global
strong connectivity. -/
theorem itineraries (r : Q → List A) (ends : ∀ x, run δ (r x) p = x)
    (prices : ∀ x, (r x).length ≤ t)
    (possible : ∃ y, y ≠ p ∧ ∃ v : List A, run δ v p = run δ v y)
    (enough : (∑ x, (Fintype.card Q - (out δ (r x)).card)) < 2*(s+1)) :
    ∃ y, y ≠ p ∧ MeetBy δ (t + s + 1) p y := by
  by_contra b
  have saf : Safe δ {p} (t + s + 1) := by
    intro w d x mx y e
    obtain rfl := mem_singleton.mp mx
    by_contra n
    exact b ⟨y,Ne.symm n,⟨w,d,e⟩⟩
  obtain ⟨y,d,m⟩ := possible
  have f : Beyond δ s := ⟨p,y,m,fun v ↦ b ⟨y,d,v.extend (by omega)⟩⟩
  have sum : volume δ (s+1) ≤
      ∑ x, (Fintype.card Q - (out δ (r x)).card + 1) := by
    apply sum_le_sum
    intro x _
    have p₁ := prices x
    have e := narrow (v:=r x) (h:=s+1) (saf.lower (by omega))
    rw [ends x] at e
    have u := card_inter_add_card_union (out δ (r x)) (near δ univ (s+1) x)
    have l := card_le_univ (out δ (r x) ∪ near δ univ (s+1) x)
    rw [e,card_singleton] at u
    omega
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at sum
  have i := f.size
  omega

/-- If every state can be reached with cost at most t and loss at most d,
a mergeable root can meet another state within t plus floor(nd/2) plus one. -/
theorem efficient (g : ∀ x, ∃ v : List A, run δ v p = x ∧
      v.length ≤ t ∧ Fintype.card Q ≤ (out δ v).card + k)
    (possible : ∃ y, y ≠ p ∧ ∃ v : List A, run δ v p = run δ v y) :
    ∃ y, y ≠ p ∧ MeetBy δ (t + Fintype.card Q*k/2 + 1) p y := by
  choose r e h d using g
  apply itineraries r e h possible
  have l : (∑ x, (Fintype.card Q - (out δ (r x)).card)) ≤ (∑ _ : Q, k) :=
    sum_le_sum (fun i _ ↦ by have j := d i; omega)
  simp only [sum_const,card_univ,smul_eq_mul] at l
  omega

theorem cwa (sc : TransitiveAction δ)
    (g : ∀ w : List A, w.length ≤ Fintype.card Q - 1 →
      Fintype.card Q ≤ (out δ w).card + k)
    (possible : ∃ y, y ≠ p ∧ ∃ v : List A, run δ v p = run δ v y) :
    ∃ y, y ≠ p ∧ MeetBy δ (Fintype.card Q + Fintype.card Q*k/2) p y := by
  have enough : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨p⟩
  rw [show Fintype.card Q + Fintype.card Q*k/2 =
    Fintype.card Q - 1 + Fintype.card Q*k/2 + 1 by omega]
  refine efficient ?_ possible
  intro x
  obtain ⟨v,d,e⟩ := sc.short p x
  exact ⟨v,e,d,g v d⟩

#print axioms profit
#print axioms reach
#print axioms cwa

end Cerny111

