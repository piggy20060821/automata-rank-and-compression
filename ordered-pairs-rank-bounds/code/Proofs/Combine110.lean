/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Split110

/-!
# Making one real word from different component words on the same alphabet
-/

@[expose] public section

noncomputable section

namespace Cerny110

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable [Fintype Q] {S P : Finset Q} {L : ℕ}

def RegionCost (δ : A → Q → Q) (S : Finset Q) (k L : ℕ) (v : List A) :=
  ∃ w : List A, k*w.length ≤ S.card*L ∧ (go δ S w).card ≤ (go δ S v).card

omit [Fintype Q] in
theorem split_rank (cl : Closed δ X) (cl' : Closed δ Y) (dis : Disjoint X Y) (v : List A) :
    (go δ (X∪Y) v).card = (go δ X v).card + (go δ Y v).card := by
  rw [go,image_union]
  exact card_union_of_disjoint (dis.mono (cl.words v) (cl'.words v))

omit [Fintype Q] in
theorem sew (closedX : Closed δ X) (closedY : Closed δ Y) (dis : Disjoint X Y)
    (p : RegionCost δ X k L v) (q : RegionCost δ Y k L v) :
    RegionCost δ (X∪Y) k L v := by
  obtain ⟨u,du,lu⟩ := p
  obtain ⟨w,dw,lw⟩ := q
  refine ⟨u++w,?_,?_⟩
  · rw [List.length_append,Nat.mul_add,card_union_of_disjoint dis,Nat.add_mul]
    exact Nat.add_le_add du dw
  rw [split_rank closedX closedY dis, split_rank closedX closedY dis,go_append,go_append]
  exact Nat.add_le_add ((go_le ..).trans lu)
    ((card_le_card (go_mono δ (closedY.words u) w)).trans lw)

theorem retreat (budget : k * Fintype.card Q ≤ L) (sub : X ⊆ S)
    (price : w.length ≤ (S.card - X.card)*Fintype.card Q) (hit : go δ S w ⊆ X)
    (p : RegionCost δ X k L v) : RegionCost δ S k L v := by
  obtain ⟨u,c,l⟩ := p
  refine ⟨w++u,?_,?_⟩
  · rw [List.length_append,Nat.mul_add]
    have short : k*w.length ≤ (S.card-X.card)*L :=
      (Nat.mul_le_mul_left k price).trans (by
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ budget)
    have z := Nat.add_le_add short c
    rw [← Nat.add_mul,Nat.sub_add_cancel (card_le_card sub)] at z
    exact z
  rw [go_append]
  exact (card_le_card (go_mono δ hit u)).trans (l.trans (card_le_card (go_mono δ sub v)))

theorem combine (budget : k * Fintype.card Q ≤ L)
    (inside : ∀ X : Finset Q, Closed δ X → Inside δ X → RegionCost δ X k L v)
    (cl : Closed δ S) : RegionCost δ S k L v := by
  suffices aux : ∀ m, ∀ X : Finset Q, X.card = m → Closed δ X → RegionCost δ X k L v from
    aux _ _ rfl cl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X size keep
    by_cases sc : Inside δ X
    · exact inside X keep sc
    obtain ⟨C,F,i,j,cc,cf,dis,c,f,w,d,l⟩ := split_region keep sc
    have r := sew cc cf dis (ih C.card (by omega) C rfl cc) (ih F.card (by omega) F rfl cf)
    rw [← card_union_of_disjoint dis] at d
    exact retreat budget (union_subset i j) d l r

#print axioms Cerny110.combine

end Cerny110
