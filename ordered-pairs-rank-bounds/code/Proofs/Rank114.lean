/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Finite114
public import Restrict110

/-!
# Uniform bound for arbitrary action, alphabet and attainable rank threshold
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

theorem all_components {P H : ℕ} (big : 10800000 ≤ P) (height : 4^(P^2) ≤ H)
    (δ : A → Q → Q) (z : List A) :
    ∃ w : List A, 90000*w.length ≤ 12998*(Fintype.card Q)^3 +
      overhead P H*(Fintype.card Q)^2 ∧ (out δ w).card ≤ (out δ z).card := by
  let n := Fintype.card Q
  let L := 12998*n^2 + overhead P H*n
  have budget : 90000*n ≤ L :=
    (Nat.mul_le_mul_right n (overhead_large P H)).trans (Nat.le_add_left ..)
  have localCost (S : Finset Q) (cl : Closed δ S) (sc : Inside δ S) :
      RegionCost δ S 90000 L z := by
    obtain ⟨w,d,h⟩ := connected_bound big height (local_sc cl sc) z
    rw [local_rank,local_rank] at h
    rw [Fintype.card_coe] at d
    have sub : S.card ≤ n := card_le_univ _
    refine ⟨w,d.trans ?_,h⟩
    rw [show 12998*S.card^3 + overhead P H*S.card^2 =
      S.card*(12998*S.card^2 + overhead P H*S.card) by ring]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sub 2)) (Nat.mul_le_mul_left _ sub))
  obtain ⟨w,d,h⟩ := combine budget localCost (S:=univ) (fun _ ↦ subset_univ _)
  rw [card_univ] at d
  refine ⟨w,d.trans ?_,h⟩
  unfold L n
  exact le_of_eq (by ring)

/-- A single coefficient works simultaneously for every finite state type
and every alphabet of the given universes, even for nonsynchronizing actions. -/
theorem uniform.{u,v} :
    ∃ U : ℕ, ∀ {Q : Type u} {A : Type v} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q) (r : ℕ), (∃ z : List A, (out δ z).card ≤ r) →
      ∃ w : List A, 90000*w.length ≤ 12998*(Fintype.card Q)^3 +
        U*(Fintype.card Q)^2 ∧ (out δ w).card ≤ r := by
  let P : ℕ := 10800000
  refine ⟨overhead P (4^(P^2)),?_⟩
  intro Q A _ _ δ r z
  obtain ⟨v,h⟩ := z
  obtain ⟨w,d,a⟩ := all_components (P:=P) le_rfl le_rfl δ v
  exact ⟨w,d,a.trans h⟩

theorem thirteen_ninetieths.{u,v} :
    ∃ N : ℕ, ∀ {Q : Type u} {A : Type v} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q) (r : ℕ), N ≤ Fintype.card Q →
      (∃ z : List A, (out δ z).card ≤ r) →
      ∃ w : List A, 90*w.length ≤ 13*(Fintype.card Q)^3 ∧ (out δ w).card ≤ r := by
  obtain ⟨N,b⟩ := uniform.{u,v}
  refine ⟨N,?_⟩
  intro Q A _ _ δ r enough poss
  obtain ⟨w,h,t⟩ := b δ r poss
  refine ⟨w,?_,t⟩
  have e := Nat.mul_le_mul_right ((Fintype.card Q)^2) enough
  linarith only [h,e,Nat.zero_le ((Fintype.card Q)^3)]

#print axioms uniform
#print axioms thirteen_ninetieths

/-- Direct word semantics of the reset corollary. -/
theorem reset_bound.{u,v} :
    ∃ N : ℕ, ∀ {Q : Type u} {A : Type v} [Fintype Q]
      (δ : A → Q → Q), N ≤ Fintype.card Q →
      (∃ z : List A, ∃ q : Q, ∀ x : Q, z.foldl (fun s a ↦ δ a s) x = q) →
      ∃ w : List A, 90*w.length ≤ 13*(Fintype.card Q)^3 ∧
        ∃ q : Q, ∀ x : Q, w.foldl (fun s a ↦ δ a s) x = q := by
  classical
  obtain ⟨N,b⟩ := thirteen_ninetieths.{u,v}
  refine ⟨N,?_⟩
  intro Q A _ δ enough possible
  obtain ⟨z,q,h⟩ := possible
  have sub : out δ z ⊆ {q} := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_go.mp hx
    exact mem_singleton.mpr (h y)
  obtain ⟨w,l,p⟩ := b δ 1 enough ⟨z,(card_le_card sub).trans (by simp)⟩
  refine ⟨w,l,run δ w q,?_⟩
  intro x
  exact card_le_one.mp p _ (run_mem (mem_univ x) δ w) _ (run_mem (mem_univ q) δ w)

#print axioms reset_bound

end Cerny114
