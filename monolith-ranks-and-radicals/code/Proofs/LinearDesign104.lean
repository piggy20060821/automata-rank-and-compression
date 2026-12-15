/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Connected104
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Incidence counts for a family of pairwise linear sets
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

namespace Design

variable {Q : Type*} [DecidableEq Q]

def star (D : Finset (Finset Q)) (x : Q) := D.filter (fun E ↦ x ∈ E)

structure Linear (D : Finset (Finset Q)) (r : ℕ) : Prop where
  uniform : ∀ E ∈ D, E.card = r
  thin : ∀ E ∈ D, ∀ F ∈ D, E ≠ F → (E ∩ F).card ≤ 1

def Regular (D : Finset (Finset Q)) (k : ℕ) := ∀ x, (star D x).card = k

variable {D : Finset (Finset Q)} {r k : ℕ}

@[simp] theorem mem_star {x : Q} {E : Finset Q} : E ∈ star D x ↔ E ∈ D ∧ x ∈ E :=
  mem_filter

theorem incidence (D : Finset (Finset Q)) (B : Finset Q) :
    ∑ x ∈ B, (star D x).card = ∑ E ∈ D, (B ∩ E).card := by
  calc
    _ = ∑ x ∈ B, ∑ E ∈ D, if x ∈ E then 1 else (0 : ℕ) := by simp [sum_boole,star]
    _ = ∑ E ∈ D, ∑ x ∈ B, if x ∈ E then 1 else (0 : ℕ) := sum_comm
    _ = _ := by simp

theorem Regular.sum (g : Regular D k) (B : Finset Q) :
    ∑ E ∈ D, (B ∩ E).card = B.card * k := by
  rw [← incidence]
  exact sum_const_nat (fun x _ ↦ g x)

theorem Linear.cover (l : Linear D r) (C : Finset Q) (inside : ∀ E ∈ D, E ⊆ C) :
    2 * r * D.card + D.card ≤ 2 * C.card + D.card * D.card := by
  induction D using Finset.induction_on generalizing C with
  | empty => simp
  | @insert E D hn prev =>
    have lp : Linear D r :=
      ⟨fun F h ↦ l.uniform F (mem_insert_of_mem h),
       fun F h T j ↦ l.thin F (mem_insert_of_mem h) T (mem_insert_of_mem j)⟩
    let U := D.biUnion id
    have inc (F) (p : F ∈ D) : F ⊆ U :=
      fun x q ↦ mem_biUnion.mpr ⟨F,p,q⟩
    have pp := prev lp U inc
    have bounds : U ∪ E ⊆ C := by
      intro x hx
      rcases mem_union.mp hx with hu|he
      · obtain ⟨F,q,j⟩ := mem_biUnion.mp hu
        exact inside F (mem_insert_of_mem q) j
      exact inside E (mem_insert_self _ _) he
    have isub : U ∩ E ⊆ D.biUnion (fun F ↦ F ∩ E) := by
      intro x hx
      obtain ⟨hu,he⟩ := mem_inter.mp hx
      obtain ⟨F,q,j⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨F,q,mem_inter.mpr ⟨j,he⟩⟩
    have overlap : (U ∩ E).card ≤ D.card := by
      refine le_trans ((card_le_card isub).trans card_biUnion_le) ?_
      have h : ∑ F ∈ D, (F ∩ E).card ≤ ∑ _F ∈ D, (1 : ℕ) := by
        refine sum_le_sum (fun F hF ↦ l.thin F (mem_insert_of_mem hF)
          E (mem_insert_self _ _) ?_)
        intro e
        exact hn (e ▸ hF)
      simpa using h
    have t := card_union_add_card_inter U E
    rw [l.uniform E (mem_insert_self _ _)] at t
    rw [card_insert_of_notMem hn]
    have cap := card_le_card bounds
    nlinarith only [pp,t,overlap,cap]

theorem Linear.mainAndOthers (l : Linear D r) (g : Regular D k)
    {E B : Finset Q} {R : Finset (Finset Q)} (rd : R ⊆ D)
    (he : E ∈ R) (be : B ⊆ E) (live : ∀ X ∈ D, (B ∩ X).Nonempty → X ∈ R) :
    B.card * k + 1 ≤ B.card + R.card := by
  let f := fun X ↦ (B ∩ X).card
  have each : ∑ X ∈ D, f X = ∑ X ∈ R, f X := by
    symm
    apply sum_subset rd
    intro X hX n
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun p ↦ n (live X hX p)))
  have count : ∑ X ∈ R.erase E, f X ≤ (R.erase E).card := by
    have h : ∑ X ∈ R.erase E, f X ≤ ∑ _X ∈ R.erase E, (1 : ℕ) := by
      apply sum_le_sum
      intro X hx
      obtain ⟨e,q⟩ := mem_erase.mp hx
      exact (card_le_card (inter_subset_inter be (Subset.refl X))).trans
        (l.thin _ (rd he) _ (rd q) e.symm)
    simpa using h
  have t := sum_erase_add R f he
  rw [show f E = B.card by simp [f,inter_eq_left.mpr be]] at t
  have k' : ∑ X ∈ D, f X = B.card * k := g.sum B
  have s := card_erase_add_one he
  omega

variable [Fintype Q]

theorem Linear.balance (l : Linear D r) (g : Regular D k) :
    D.card * r = Fintype.card Q * k := by
  have q := g.sum univ
  simp only [univ_inter,card_univ] at q
  exact (sum_const_nat (s := D) (f := card) l.uniform).symm.trans q

theorem Linear.half (l : Linear D r) (nm : 1 < D.card) :
    2*r ≤ Fintype.card Q + 1 := by
  obtain ⟨E,a,F,b,t⟩ := one_lt_card.mp nm
  have w := card_union_add_card_inter E F
  rw [l.uniform E a,l.uniform F b] at w
  have u := (E ∪ F).card_le_univ
  have p := l.thin E a F b t
  omega

omit [Fintype Q] in
theorem Linear.neighbours (l : Linear D r) (g : Regular D k)
    (ne : D.Nonempty) : r*k+1 ≤ r + D.card := by
  obtain ⟨E,he⟩ := ne
  have b := l.mainAndOthers g (Subset.refl D) he (Subset.refl E) (fun _ e _ ↦ e)
  rwa [l.uniform E he] at b

theorem Linear.independent (l : Linear D r) (g : Regular D k)
    {B : Finset Q} (nb : B.Nonempty) (small : ∀ E ∈ D, (B ∩ E).card ≤ 1) :
    k*r + B.card ≤ Fintype.card Q + k := by
  obtain ⟨x,hx⟩ := nb
  let T := star D x
  have t : T.card = k := g x
  have one (z : Q) (hz : z ∉ B) : (star T z).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro E he F hf
    obtain ⟨a,b⟩ := mem_star.mp (mem_star.mp he).1
    have c := (mem_star.mp he).2
    obtain ⟨u,v⟩ := mem_star.mp (mem_star.mp hf).1
    have w := (mem_star.mp hf).2
    by_contra eq
    have e := card_le_one.mp (l.thin E a F u eq)
      z (mem_inter.mpr ⟨c,w⟩) x (mem_inter.mpr ⟨b,v⟩)
    exact hz (e.symm ▸ hx)
  have cap : ∑ z ∈ univ \ B, (star T z).card ≤ (univ \ B).card := by
    have h : ∑ z ∈ univ \ B, (star T z).card ≤ ∑ _z ∈ univ \ B, (1 : ℕ) :=
      sum_le_sum (fun z hz ↦ one z (mem_sdiff.mp hz).2)
    simpa using h
  have a : ∑ E ∈ T, r ≤ ∑ E ∈ T, (((univ \ B) ∩ E).card + 1) := by
    apply sum_le_sum
    intro E he
    have u := (mem_star.mp he).1
    have e : (univ \ B) ∩ E = E \ B := by ext; simp [and_comm]
    rw [e,← l.uniform _ u]
    have c := small E u
    rw [inter_comm] at c
    have d := card_sdiff_add_card_inter E B
    omega
  rw [sum_add_distrib,← incidence] at a
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,t] at a
  have b := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ] at b
  omega

end Design

end Cerny104
