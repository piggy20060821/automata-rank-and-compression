/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Witnesses177
public import Last177
public import Attack180

/-!
# A short image with small losses simultaneously under every inexpensive suffix
-/

@[expose] public section

noncomputable section

namespace Cerny180

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}
open Cerny177.Waves Cerny177.Short
namespace Bridge
variable {i j k l h m H J K L N D₀ : ℕ} {R r : List A}

/-- The price of time is an integer. No change of rank is rounded. -/
def offer (δ : A → Q → Q) (i : ℕ) (R : List A) :=
  Fintype.card Q*(out δ R).card + i*R.length

def low (δ : A → Q → Q) (i : ℕ) :=
  Nat.find (show ∃ c, ∃ w, offer δ i w = c from ⟨_,[],rfl⟩)

theorem low_hit (δ : A → Q → Q) (i : ℕ) : ∃ R, offer δ i R = low δ i :=
  Nat.find_spec (show ∃ c, ∃ w, offer δ i w = c from ⟨_,[],rfl⟩)

theorem pay (δ : A → Q → Q) (i : ℕ) (R : List A) :
    low δ i ≤ offer δ i R := Nat.find_min' (show ∃ c, ∃ w, offer δ i w = c from ⟨_,[],rfl⟩) ⟨R,rfl⟩

theorem base (δ : A → Q → Q) (i : ℕ) : low δ i ≤ (Fintype.card Q)^2 := by
  apply (pay δ i []).trans
  simp [offer,out,pow_two]

theorem rises (δ : A → Q → Q) (D : ℕ) (pos : 0 < D) :
    ∃ j < D, D*low δ (2^(j+1)) ≤ D*low δ (2^j)+(Fintype.card Q)^2 := by
  by_contra! bad
  have many (j : ℕ) (pj : 0 < j) (lj : j ≤ D) :
      j*(Fintype.card Q)^2 < D*low δ (2^j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have t := bad j (by omega)
      rw [Nat.succ_mul]
      by_cases h : j = 0
      · subst j
        rw [zero_mul]
        omega
      have := ih (by omega) (by omega)
      omega
  exact (many D pos le_rfl).not_ge (Nat.mul_le_mul_left _ (base δ _))

/-- The parameter 2^j is not fixed before seeing the automaton. -/
theorem select (δ : A → Q → Q) (D : ℕ) (pos : 0 < D) :
    ∃ (i : ℕ) (R : List A), 1 ≤ i ∧ i ≤ 2^D ∧ D*i*R.length ≤ 2*(Fintype.card Q)^2 ∧
      ∀ w : List A, Fintype.card Q*(out δ R).card ≤
        Fintype.card Q*(out δ (R++w)).card + i*w.length := by
  obtain ⟨j,lj,h⟩ := rises δ D pos
  obtain ⟨R,eq⟩ := low_hit δ (2^(j+1))
  refine ⟨_,R,show 1 ≤ 2^(j+1) from Nat.one_le_two_pow,Nat.pow_le_pow_right (by decide) lj,?_,?_⟩
  · have a := Nat.mul_le_mul_left D (pay δ (2^j) R)
    rw [← eq,offer,pow_succ] at h
    unfold offer at a
    rw [pow_succ]
    nlinarith only [h,a]
  intro w
  have t := pay δ (2^(j+1)) (R++w)
  rw [← eq,offer,offer,List.length_append,Nat.mul_add] at t
  omega

theorem controls (np : 0 < Fintype.card Q)
    (all : ∀ w : List A, Fintype.card Q*(out δ R).card ≤
      Fintype.card Q*(out δ (R++w)).card + i*w.length)
    (h : u.length ≤ k*Fintype.card Q) :
    (out δ R).card ≤ (out δ (R++u)).card + i*k := by
  apply Nat.le_of_mul_le_mul_left _ np
  rw [Nat.mul_add,Nat.mul_comm _ (i*k),Nat.mul_assoc]
  exact (all u).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)

#print axioms select

end Bridge

end Cerny180
