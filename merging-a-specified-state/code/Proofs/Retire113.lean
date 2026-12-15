/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Marks113
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# An upper bound on the first collision of a specified state from any short low-rank word
-/

@[expose] public section

noncomputable section

namespace Cerny113

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

open Cerny110 Cerny111 Cerny112

abbrev Alone (δ : A → Q → Q) (p : Q) (t : ℕ) := Cerny111.Safe δ {p} t

def Catch (δ : A → Q → Q) (p : Q) (t : ℕ) : Prop :=
  ∃ y, y ≠ p ∧ MeetBy δ t p y

omit [Fintype Q] [DecidableEq Q] in
theorem Catch.extend (hit : Catch δ p h) (pay : h ≤ t) : Catch δ p t := by
  obtain ⟨y,m,b⟩ := hit
  exact ⟨y,m,b.extend pay⟩

omit [Fintype Q] in
theorem no_hit (h : ¬ Catch δ p t) : Alone δ p t := by
  intro w d x mx y e
  obtain rfl := mem_singleton.mp mx
  by_contra n
  exact h ⟨y,Ne.symm n,⟨w,d,e⟩⟩

theorem basic_catch (sz : 2 ≤ Fintype.card Q) (p : Q) (small : (out δ w).card ≤ 1) :
    Catch δ p w.length := by
  have e := card_univ (α:=Q)
  obtain ⟨x,_,y,_,ne⟩ := one_lt_card.mp
    (show 1 < (univ : Finset Q).card by omega)
  have other : ∃ x, x ≠ p := by
    by_cases h : x = p
    · exact ⟨y,h ▸ ne.symm⟩
    exact ⟨x,h⟩
  obtain ⟨z,no⟩ := other
  exact ⟨z,no,w,le_rfl, card_le_one.mp small _ (run_mem (mem_univ _) δ w)
    _ (run_mem (mem_univ _) δ w)⟩

theorem any_pair (small : (out δ v).card ≤ 1) (big : 2 ≤ (out δ w).card) :
    ∃ x ∈ out δ w, ∃ y ∈ out δ w, MeetBy δ (w.length + (Fintype.card Q-1)) x y ∧ x ≠ y := by
  obtain ⟨a,c,d⟩ := Cerny105.bridge (w:=v) δ w (by omega)
  by_contra! b
  have all : Hard δ (out δ w) (w.length + (Fintype.card Q-1)) := by
    intro x mx y my pay
    exact b x mx y my pay
  have sz := card_le_univ (out δ w)
  rw [List.append_assoc,out_append,hard_iff.mp all _
    (by rw [List.length_append]; omega)] at d
  omega

/-- Each two removed candidates pay for one prefix of length n−2, and
the final bridge can use a second copy of every prefix. -/
theorem balance {w : List A} (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1)
    (bill : 2*w.length + (Fintype.card Q-1) +
      (free δ p w).card * (Fintype.card Q-2) ≤ t) : Catch δ p t := by
  by_contra b
  have safe := no_hit b
  by_cases low : (out δ w).card ≤ 1
  · exact b ((basic_catch sz p low).extend (by omega))
  obtain ⟨x,mx,y,my,c,e⟩ := any_pair (w:=w) small (by omega)
  obtain ⟨a,d⟩ := leaves_pair (p:=p) (safe.lower (by omega)) mx my c e
  have enough : 2 ≤ (free δ p w).card := one_lt_card.mpr ⟨x,a,y,d,e⟩
  have l := Nat.mul_le_mul_right (Fintype.card Q-2) enough
  obtain ⟨u,du,f,_⟩ := retire sc (p:=p) (safe.lower (by omega)) mx my c e
  have m := Nat.mul_le_mul_right (Fintype.card Q-2) f
  rw [Nat.add_mul] at m
  exact b (balance (w:=u++w) sc sz small (by rw [List.length_append];omega))
termination_by (free δ p w).card
decreasing_by omega

theorem from_word (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (p : Q) (w : List A) :
    Catch δ p (2*w.length + (Fintype.card Q-1) +
      ((out δ w).card-1) * (Fintype.card Q-2)) := by
  have l := free_count δ p w
  exact balance (v:=v) (w:=w) sc sz small
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

#print axioms from_word

end Cerny113
