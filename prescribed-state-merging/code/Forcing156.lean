/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Compose156

/-!
# Root selection for arbitrary transfers
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Growth

open Finset Cerny104 Cerny155.Redirect Cerny156.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V C R P D E X Y Z : Finset Q} {L T h t l j i k b : ℕ} {u v w : List A} {x y : Q}

/-- The two constructive ingredients used by the graph argument. The
alphabet may itself be infinite. No finiteness of the word space is used. -/
structure Forcing (δ : A → Q → Q) (L T k : ℕ) : Prop where
  point : ∀ x : Q, ∃ u : List A, ∃ R P, Transfer δ L T u R P ∧
    u.length ≤ k ∧ x ∈ R
  increase : ∀ X, Free δ (L+k) X → ∃ u : List A, ∃ R P,
    Transfer δ L T u R P ∧ u.length ≤ k ∧ X.card < (liftSet δ u R P X).card

theorem Forcing.repeat (f : Forcing δ L T k) (a : Free δ h X)
    (lim : L+j*k ≤ h) (up : h ≤ T) :
    ∃ u : List A, ∃ R P, Transfer δ L T u R P ∧ u.length ≤ j*k ∧
      X.card+j ≤ (liftSet δ u R P X).card := by
  induction j generalizing X h with
  | zero =>
    refine ⟨[],∅,univ,plain ..,by simp,?_⟩
    simpa only [Nat.add_zero] using (plain δ [] L T).grow X (a.down (by simp_all))
  | succ j ih =>
    rw [Nat.succ_mul] at lim ⊢
    obtain ⟨u,R,P,g,d,s⟩ := f.increase X (a.down (by omega))
    obtain ⟨v,D,E,z,y,e⟩ := ih (g.move a (by omega : h-u.length+u.length ≤ h)
      (by omega)) (by omega) (by omega)
    refine ⟨u++v,_,_,g.chain z (by rw [List.length_append];omega),
      by rw [List.length_append];omega,?_⟩
    rw [repr]
    omega

/-- A closed degree bound is needed only in the inner range. The price
for each new point is k units of the original alphabet. -/
theorem Forcing.root (f : Forcing δ L T k)
    {K U : ℕ} (kp : 0 < k) (pos : 0 < K)
    (bill : k * Fintype.card Q ≤ b*K)
    (lim : L+b+k ≤ T) (time : U+b+k ≤ T) :
    ∃ v : List A, ∃ R P, Transfer δ L T v R P ∧ v.length ≤ b ∧
      ∀ x ∈ P.image (run δ v), ∃ M : Finset Q, M.card ≤ K ∧
        ∀ y ∈ P.image (run δ v), y ∉ M → Apart δ U x y := by
  let price (v : List A) (P : Finset Q) := v.length*K + k*(P.image (run δ v)).card
  have m : ∃ i : ℕ, ∃ v : List A, ∃ R P, Transfer δ L T v R P ∧ price v P = i :=
    ⟨_,[],∅,univ,plain ..,rfl⟩
  obtain ⟨v,R,P,c,e⟩ := Nat.find_spec m
  have best {u : List A} {D E} (q : Transfer δ L T u D E) : price v P ≤ price u E :=
    e.le.trans (Nat.find_min' m ⟨u,D,E,q,rfl⟩)
  have cheap := best (plain δ [] L T)
  have small : v.length*K ≤ b*K := calc
    _ ≤ price v P := Nat.le_add_right ..
    _ ≤ price [] univ := cheap
    _ ≤ k*Fintype.card Q := by
      simp only [price,List.length_nil,Nat.zero_mul,zero_add]
      exact Nat.mul_le_mul_left _ (card_le_univ _)
    _ ≤ _ := bill
  have vl := le_of_mul_le_mul_right small pos
  refine ⟨v,R,P,c,vl,?_⟩
  intro x a
  obtain ⟨y,t,rfl⟩ := mem_image.mp a
  obtain ⟨u,D,E,q,ul,z⟩ := f.point y
  have step := q.chain c (by rw [List.length_append];omega)
  let J := P.image (run δ v)
  let I := (domain δ u E P).image (run δ (u++v))
  have h : I ⊆ J := narrower ..
  have x : (J \ I).card ≤ K := by
    have opt := best step
    simp only [price,List.length_append,Nat.add_mul] at opt
    have opt' : v.length*K+k*J.card ≤ u.length*K+v.length*K+k*I.card := opt
    have add := congrArg (k * ·) (card_sdiff_add_card_eq_card h)
    rw [Nat.mul_add] at add
    have size := Nat.mul_le_mul_right K ul
    apply le_of_mul_le_mul_left _ kp
    omega
  refine ⟨J \ I,x,?_⟩
  intro b hb hn
  have i : b ∈ I := of_not_not fun no ↦ hn (mem_sdiff.mpr ⟨hb,no⟩)
  obtain ⟨p,a,rfl⟩ := mem_image.mp i
  have old : run δ v y ∈ liftSet δ v R P D :=
    mem_union_right _ (mem_image.mpr ⟨y,mem_inter.mpr ⟨z,t⟩,rfl⟩)
  exact (step.apart _ old _ a).down (by rw [List.length_append];omega)

#print axioms Forcing.root
#print axioms Forcing.repeat

end Growth

end Cerny156
