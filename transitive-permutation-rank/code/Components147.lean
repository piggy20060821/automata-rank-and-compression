/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Links147
public import Common110

/-!
# When two successive partitions agree they define a congruence
-/

@[expose] public section

noncomputable section

namespace Cerny147

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V S D E : Finset Q} {x y z p q : Q} {u v w : List A}
    {n m r t i j k h l d e s a b c L B C H R K T : ℕ}

open scoped Classical

/-- The same-class relation for the current window of prefix tests. -/
def relation (δ : A → Q → Q) (L t : ℕ) : Setoid Q where
  r := Same δ L t
  iseqv := ⟨refl δ L t,fun a ↦ a.rev,fun a b ↦ a.trans b⟩

abbrev Parts (δ : A → Q → Q) (L t : ℕ) := Quotient (relation δ L t)

def label (δ : A → Q → Q) (L t : ℕ) : Q → Parts δ L t := Quotient.mk _

omit [DecidableEq Q] in
theorem label_eq : label δ L t x = label δ L t y ↔ Same δ L t x y :=
  ⟨Quotient.exact,Quotient.sound (s:=relation δ L t)⟩

def ClosedAt (δ : A → Q → Q) (L t : ℕ) : Prop :=
  ∀ ⦃x y⦄, Same δ L t x y → Same δ L (t+1) x y

omit [DecidableEq Q] in
theorem ClosedAt.letter (a : ClosedAt δ L t) (b : A)
    ⦃x y : Q⦄ (e : Same δ L t x y) : Same δ L t (δ b x) (δ b y) := by
  obtain ⟨i,g⟩ := a e
  exact ⟨i,g.after (w:=[b]) (by simp [Nat.add_comm])⟩

omit [DecidableEq Q] in
theorem ClosedAt.words (a : ClosedAt δ L t) (e : Same δ L t x y) (w : List A) :
    Same δ L t (run δ w x) (run δ w y) := by
  induction w generalizing x y with
  | nil => exact e
  | cons b w ih => exact ih (a.letter b e)

variable [Fintype Q]

def countParts (δ : A → Q → Q) (L t : ℕ) := Fintype.card (Parts δ L t)

omit [DecidableEq Q] in
theorem at_most (δ : A → Q → Q) (L t : ℕ) : countParts δ L t ≤ Fintype.card Q :=
  Fintype.card_quotient_le _

omit [DecidableEq Q] in
theorem rise (e : ¬ ClosedAt δ L t) :
    countParts δ L t < countParts δ L (t+1) := by
  let f : Parts δ L (t+1) → Parts δ L t :=
    Quotient.map id (fun _ _ h ↦ Same.down h (Nat.le_succ t))
  refine Fintype.card_lt_of_surjective_not_injective f ?_ ?_
  · intro b
    exact ⟨label δ L (t+1) b.out,b.out_eq⟩
  intro inj
  exact e fun x y h ↦ label_eq.mp (inj (show f (label δ L (t+1) x) =
    f (label δ L (t+1) y) from label_eq.mpr h))

omit [DecidableEq Q] in
theorem find_closed (δ : A → Q → Q) (L b : ℕ) :
    ∃ t, b ≤ t ∧ t + countParts δ L b ≤ b + Fintype.card Q ∧ ClosedAt δ L t := by
  suffices aux : ∀ m i, Fintype.card Q ≤ countParts δ L i + m →
      ∃ t, i ≤ t ∧ t + countParts δ L i ≤ i + Fintype.card Q ∧ ClosedAt δ L t from
    aux (Fintype.card Q) b (by omega)
  intro m
  induction m with
  | zero =>
    intro i h
    refine ⟨i,le_rfl,by have := at_most δ L i; omega,?_⟩
    by_contra n
    have := rise n
    have := at_most δ L (i+1)
    omega
  | succ m ih =>
    intro i h
    by_cases stop : ClosedAt δ L i
    · exact ⟨i,le_rfl,by have := at_most δ L i; omega,stop⟩
    have := rise stop
    obtain ⟨t,l,c,f⟩ := ih (i+1) (by omega)
    exact ⟨t,by omega,by omega,f⟩

#print axioms find_closed

end Cerny147
