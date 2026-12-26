/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Early152
public import All151

/-!
# Paying for part of the possible rank loss without strong connectivity
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny114 Cerny116

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}


def PartialCost (δ : A → Q → Q) (S : Finset Q) (s K : ℕ) (v : List A) :=
  ∃ w : List A, s*w.length ≤ S.card*K ∧
    ((go δ S w).card ≤ (go δ S v).card ∨ 2*(go δ S w).card < S.card+(go δ S v).card)

omit [Fintype Q] in
theorem sew_part (cx : Closed δ X) (cy : Closed δ Y) (dis : Disjoint X Y)
    (p : PartialCost δ X s K v) (q : PartialCost δ Y s K v) :
    PartialCost δ (X∪Y) s K v := by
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

theorem pass_part (budget : s*Fintype.card Q ≤ K) (sub : X ⊆ S)
    (fee' : w.length ≤ (S.card - X.card)*Fintype.card Q) (hit : go δ S w ⊆ X)
    (p : PartialCost δ X s K v) : PartialCost δ S s K v := by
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

theorem combine_part (budget : s*Fintype.card Q ≤ K)
    (inside : ∀ X : Finset Q, Closed δ X → Inside δ X → PartialCost δ X s K v)
    (cl : Closed δ S) : PartialCost δ S s K v := by
  induction S using Finset.strongInductionOn with
  | _ X ih =>
    by_cases sc : Inside δ X
    · exact inside X cl sc
    obtain ⟨C,F,i,j,cc,cf,dis,c,f,w,b,l⟩ := split_region cl sc
    have a : C ⊂ X := ⟨i,fun h ↦ (not_le_of_gt c) (card_le_card h)⟩
    have u : F ⊂ X := ⟨j,fun h ↦ (not_le_of_gt f) (card_le_card h)⟩
    have r := sew_part cc cf dis (ih C a cc) (ih F u cf)
    rw [← card_union_of_disjoint dis] at b
    exact pass_part budget (union_subset i j) b l r

#print axioms combine_part

end Cerny152
