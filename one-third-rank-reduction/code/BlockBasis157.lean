/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RigidActual156

/-!
# Keeping blocks of actual origins throughout an entire path
-/

@[expose] public section

noncomputable section

namespace Cerny157.Block

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154 Cerny156.Rigid
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W F X Y I J P R : Finset Q} {a b x y z : Q}
    {u p v q w : List A} {h H L T M t k j : ℕ}

/-- A block is met after p for every allowed earlier input. The member of the
block which is present may change with the earlier input. -/
def Kept (δ : A → Q → Q) (H : ℕ) (p : List A) (I : Finset Q) : Prop :=
  ∀ u : List A, u.length ≤ H → ∃ x ∈ I, x ∈ out δ (u ++ p)

/-- Holding a whole block excludes every member of another. -/
def Excludes (δ : A → Q → Q) (H L T : ℕ) (I J : Finset Q) : Prop :=
  ∀ p : List A, p.length + T ≤ L → Kept δ H p I → ∀ y ∈ J, y ∉ out δ p

/-- The symmetric conflict on blocks at the initial cut. -/
def Joined (δ : A → Q → Q) (H L T : ℕ) (I J : Finset Q) : Prop :=
  Excludes δ H L T I J ∧ Excludes δ H L T J I

/-- Each selected label has nonempty origins of its own, with no pair of
origin blocks in conflict. -/
def Pack (δ : A → Q → Q) (H L T : ℕ) (w : List A) (X : Finset Q) : Prop :=
  ∃ D : Q → Finset Q,
    (∀ x ∈ X, (D x).Nonempty ∧ ∀ z ∈ D x, run δ w z = x) ∧
    ∀ x ∈ X, ∀ y ∈ X, ¬ Joined δ H L T (D x) (D y)

/-- Origin witnesses may depend on the pair under test. -/
def Apart (δ : A → Q → Q) (h L t : ℕ) (w : List A) (X : Finset Q) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ a b,
    run δ w a = x ∧ run δ w b = y ∧ ¬ Mutual δ h L t a b

/-- A local three-label obstruction on simultaneously marked states. -/
def NoTri (δ : A → Q → Q) (h L M : ℕ) (W : Finset Q) : Prop :=
  ∀ p : List A, p.length ≤ 3 * Fintype.card Q →
    ∀ x ∈ forced δ W p, ∀ y ∈ forced δ W p, ∀ z ∈ forced δ W p,
      Mutual δ h L M x y → Mutual δ h L M x z → Mutual δ h L M y z → False

theorem Joined.flip (e : Joined δ H L T I J) : Joined δ H L T J I := e.symm

theorem kept_singleton : Kept δ H p {x} ↔ Held δ H p x := by
  constructor
  · intro e u l
    obtain ⟨a,i,ia⟩ := e u l
    exact (mem_singleton.mp i) ▸ ia
  · exact fun e u l ↦ ⟨x,mem_singleton_self _,e u l⟩

theorem joined_singletons : Joined δ H L T {x} {y} ↔ Mutual δ H L T x y := by
  simp only [Joined,Excludes,kept_singleton,mem_singleton,forall_eq,Mutual,Separated]

theorem clear_self (safe : ∀ x, ¬ Mutual δ H L T x x) (non : I.Nonempty) :
    ¬ Joined δ H L T I I := by
  obtain ⟨x,ix⟩ := non
  intro m
  apply safe x
  have e : Separated δ H L T x x := by
    intro p l i
    exact m.1 p l (fun u b ↦ ⟨_,ix,i u b⟩) x ix
  exact ⟨e,e⟩

#print axioms clear_self

end Cerny157.Block
