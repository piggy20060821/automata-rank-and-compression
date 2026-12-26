/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ThirdReach157

/-!
# Combining closed sets with a one-third target
-/

@[expose] public section

noncomputable section

namespace Cerny157

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W B Y X S : Finset Q} {a b x y z : Q} {u p v q w : List A}
    {h j k L H M U t s c d n r m i T l g J K : ℕ}
open Cerny156.Rigid Cerny156.Reserve Cerny156.Book Cerny156.Crossing
open Cerny157.Block
variable {F : Finset Q} {e b₀ m₀ a₀ t₀ r₀ ρ κ N P D V : ℕ}
open Cerny114
variable {π : ℕ → ℕ}

def ThirdCost (δ : A → Q → Q) (S : Finset Q) (s K : ℕ) (v : List A) :=
  ∃ w : List A, s*w.length ≤ S.card*K ∧
    ((go δ S w).card ≤ (go δ S v).card ∨ 3*(go δ S w).card+2 ≤ S.card+2*(go δ S v).card)

omit [Fintype Q] in
theorem sew_third (cx : Closed δ X) (cy : Closed δ Y) (dis : Disjoint X Y)
    (p : ThirdCost δ X s K v) (q : ThirdCost δ Y s K v) :
    ThirdCost δ (X∪Y) s K v := by
  obtain ⟨u,du,lu⟩ := p
  obtain ⟨w,dw,lw⟩ := q
  refine ⟨u++w,?_,?_⟩
  · rw [List.length_append,Nat.mul_add,card_union_of_disjoint dis,Nat.add_mul]
    exact Nat.add_le_add du dw
  rw [split_rank cx cy dis,split_rank cx cy dis,go_append,go_append,
    card_union_of_disjoint dis]
  have a := go_le δ (go δ X u) w
  have b := card_le_card (go_mono δ (cy.words u) w)
  have l := go_le δ X v
  have r := go_le δ Y v
  omega

theorem pass_third (budget : s*Fintype.card Q ≤ K) (sub : X ⊆ S)
    (fee' : w.length ≤ (S.card - X.card)*Fintype.card Q) (hit : go δ S w ⊆ X)
    (p : ThirdCost δ X s K v) : ThirdCost δ S s K v := by
  obtain ⟨u,c,l⟩ := p
  refine ⟨w++u,?_,?_⟩
  · rw [List.length_append,Nat.mul_add]
    have short : s*w.length ≤ (S.card-X.card)*K :=
      (Nat.mul_le_mul_left s fee').trans (by
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ budget)
    have z := Nat.add_le_add short c
    rw [← Nat.add_mul,Nat.sub_add_cancel (card_le_card sub)] at z
    exact z
  rw [go_append]
  have a := card_le_card (go_mono δ hit u)
  have b := card_le_card (go_mono δ sub v)
  have z := card_le_card sub
  omega

theorem combine_third (budget : s*Fintype.card Q ≤ K)
    (inside : ∀ X : Finset Q, Closed δ X → Inside δ X → ThirdCost δ X s K v)
    (cl : Closed δ S) : ThirdCost δ S s K v := by
  induction S using Finset.strongInductionOn with
  | _ X ih =>
    by_cases sc : Inside δ X
    · exact inside X cl sc
    obtain ⟨C,F,i,j,cc,cf,dis,c,f,w,b,l⟩ := split_region cl sc
    have a : C ⊂ X := ⟨i,fun h ↦ (not_le_of_gt c) (card_le_card h)⟩
    have u : F ⊂ X := ⟨j,fun h ↦ (not_le_of_gt f) (card_le_card h)⟩
    have r := sew_third cc cf dis (ih C a cc) (ih F u cf)
    rw [← card_union_of_disjoint dis] at b
    exact pass_third budget (union_subset i j) b l r

#print axioms combine_third

end Cerny157
