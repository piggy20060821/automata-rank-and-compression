/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Peel117

/-!
# Count the marks and the capacity of both child regions
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}

def kept (E : ℕ → Finset Q) (J : Finset ℕ) (T : Finset Q) :=
  J.filter (fun i ↦ E i ⊆ T)

theorem Cross.compare (d : Cross E J F) (mi : i ∈ J)
    (pair : (E i).card = 2) (both : E i ⊆ S) :
    ∃ x ∈ E i, ∃ y ∈ E i, side F S x ∧ ¬side F S y := by
  obtain ⟨x,y,_,eq⟩ := card_eq_two.mp pair
  have l : x ∈ E i := by rw [eq]; simp
  have r : y ∈ E i := by rw [eq]; simp
  have b := d _ mi x y eq
  by_cases g : x ∈ F
  · exact ⟨x,l,y,r,iff_of_true g (both l),fun k ↦ b (iff_of_true g (k.mpr (both r)))⟩
  exact ⟨y,r,x,l,iff_of_true (by tauto) (both r),fun k ↦ g (k.mpr (both l))⟩

theorem Cross.count (d : Cross E J F) (pair : ∀ j ∈ J, (E j).card = 2)
    (here : ∀ j ∈ J, E j ⊆ T) (S : Finset Q) :
    J.card ≤ (kept E J (T.filter (side F S))).card +
      (kept E J (T.filter (fun x ↦ ¬side F S x))).card + (inside E J S).card := by
  apply le_trans _ (Nat.add_le_add_right (card_union_le ..) _)
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro j mj
  by_cases p : E j ⊆ S ∨ Disjoint (E j) S
  · exact mem_union_right _ (mem_filter.mpr ⟨mj,p⟩)
  apply mem_union_left
  obtain ⟨x,y,_,eq⟩ := card_eq_two.mp (pair j mj)
  have a := d _ mj x y eq
  have u : ¬ (x ∈ S ↔ y ∈ S) := by
    intro k
    apply p
    rw [eq]
    by_cases q : x ∈ S
    · exact .inl (insert_subset q (singleton_subset_iff.mpr (k.mp q)))
    exact .inr (by simp [disjoint_insert_left,q,mt k.mpr q])
  have c : side F S x ↔ side F S y := by unfold side; tauto
  have h (r : Q) (mr : r ∈ E j) : side F S r ↔ side F S x := by
    rw [eq,mem_insert,mem_singleton] at mr
    rcases mr with rfl|rfl
    · exact Iff.rfl
    exact c.symm
  by_cases p' : side F S x
  · exact mem_union_left _ (mem_filter.mpr
      ⟨mj,fun r mr ↦ mem_filter.mpr ⟨here j mj mr,(h r mr).mpr p'⟩⟩)
  exact mem_union_right _ (mem_filter.mpr
    ⟨mj,fun r mr ↦ mem_filter.mpr ⟨here j mj mr,mt (h r mr).mp p'⟩⟩)

theorem keep_erase (here : ∀ j ∈ J, E j ⊆ T) (x : Q) :
    J.card ≤ (kept E J (T.erase x)).card + (touches E J x).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro j mj
  by_cases e : x ∈ E j
  · exact mem_union_right _ (mem_filter.mpr ⟨mj,e⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mj,fun u m ↦
    mem_erase.mpr ⟨fun eq ↦ e (eq ▸ m),here _ mj m⟩⟩)

theorem Run.fund (R : Run E N K C I Y z h a)
    (sub : J ⊆ I) (mi : i ∈ J) (le : ∀ j ∈ J, j ≤ i)
    (here : ∀ j ∈ J, E j ⊆ U) (cross : Cross E J F)
    (large : 3*h ≤ K i) (scale : 2*a+1 ≤ h) (limit : U.card ≤ 2^p*h)
    (pay : ∀ x ∈ E i, (spent (N i) F U x).card < (touches E J x).card) :
    fuel z h p (U.filter (side F (C i))).card +
      fuel z h p (U.filter (fun x ↦ ¬side F (C i) x)).card +
      2*(z*K i+6*(h*h))+1 ≤ fuel z h p U.card := by
  obtain ⟨x,mx,y,my,l,r⟩ :=
    cross.compare mi (R.pair _ (sub mi)) (R.pivot _ (sub mi))
  have left := R.heavy sub mi le here cross mx large scale (pay x mx)
  have right := R.heavy sub mi le here cross my large scale (pay y my)
  simp only [part,l,iff_true] at left
  simp only [part,r,iff_false] at right
  rw [← card_filter_add_card_filter_not (s:=U) (side F (C i))] at limit ⊢
  exact fuel_split left.1 right.1 limit left.2 right.2 (by omega)

end Cerny117
