/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectPrices156

/-!
# Selecting edge-disjoint matchings while retaining each row's physical cut
-/

@[expose] public section

noncomputable section

namespace Cerny156.Crossing

open Finset

open SimpleGraph.TripartiteFromTriangles

variable {Q E I : Type*} {X : Finset E} {Y : Finset I}
    {C : Q → Q → Prop} {f : E → I → Q × Q} {g q : ℕ}

/-- At each cut the left and right labels are individually represented
without repetitions. No restriction on cross edges is needed here. -/
structure Injects (X : Finset E) (Y : Finset I) (f : E → I → Q × Q) : Prop where
  left : ∀ e ∈ X, ∀ r ∈ X, ∀ i ∈ Y, (f e i).1 = (f r i).1 → e=r
  right : ∀ e ∈ X, ∀ r ∈ X, ∀ i ∈ Y, (f e i).2 = (f r i).2 → e=r

/-- A family of explicit triangles, retaining a single physical cut per row. -/
structure Labeled (C : Q → Q → Prop) (X : Finset E) (Y : Finset I)
    (f : E → I → Q × Q) (T : Finset (Q × Q × Q)) : Prop where
  cheap : ∀ {a b z}, (a,b,z) ∈ T → C a b
  unique : ∀ {a b z w}, (a,b,z) ∈ T → (a,b,w) ∈ T → z=w
  cuts : ∀ z, ∃ i ∈ Y, ∀ {a b}, (a,b,z) ∈ T → ∃ e ∈ X, f e i = (a,b)

variable {T : Finset (Q × Q × Q)}

theorem Labeled.explicit (h : Labeled C X Y f T) (inj : Injects X Y f) :
    ExplicitDisjoint T where
  inj₀ a b z x m n := by
    obtain ⟨i,mi,v⟩ := h.cuts z
    obtain ⟨e,he,u⟩ := v m
    obtain ⟨r,hr,w⟩ := v n
    obtain rfl := inj.right _ he _ hr _ mi (by rw [u,w])
    exact (Prod.mk.inj (u.symm.trans w)).1
  inj₁ a b z y m n := by
    obtain ⟨i,mi,v⟩ := h.cuts z
    obtain ⟨e,he,u⟩ := v m
    obtain ⟨r,hr,w⟩ := v n
    obtain rfl := inj.left _ he _ hr _ mi (by rw [u,w])
    exact (Prod.mk.inj (u.symm.trans w)).2
  inj₂ _ _ _ _ m n := h.unique m n

variable [DecidableEq Q]

theorem Labeled.more {P : Finset (Q × Q)} {z : Q} {i : I}
    (h : Labeled C X Y f T) (y : i ∈ Y)
    (g : ∀ p ∈ P, C p.1 p.2 ∧ ∃ e ∈ X, f e i = p) (fresh : ∀ a b, (a,b,z) ∉ T)
    (new : ∀ p ∈ P, p ∉ pairs T) :
    Labeled C X Y f (add T z P) := by
  have old : ∀ {a b u}, (a,b,u) ∈ T → (a,b) ∈ pairs T :=
    fun {a b u} m ↦ mem_image.mpr ⟨(a,b,u),m,rfl⟩
  constructor
  · intro a b u m
    rcases mem_add.mp m with m|⟨m,_⟩
    · exact h.cheap m
    · exact (g _ m).1
  · intro a b u v m n
    rcases mem_add.mp m with m|⟨m,e⟩ <;> rcases mem_add.mp n with n|⟨n,k⟩
    · exact h.unique m n
    · exact (new _ n (old m)).elim
    · exact (new _ m (old n)).elim
    · exact e.symm.trans k
  · intro u
    by_cases e : z=u
    · subst u
      refine ⟨i,y,?_⟩
      intro a b m
      exact (g _ ((mem_add.mp m).resolve_left (fresh _ _)).1).2
    · obtain ⟨j,n,m⟩ := h.cuts u
      refine ⟨j,n,?_⟩
      intro a b k
      exact m ((mem_add.mp k).resolve_right (fun r ↦ e r.2))

variable {H : Finset ℕ} {price : Q × Q → ℕ}

private theorem select (B : Finset (Q × Q)) (inj : Injects X Y f)
    (hit : ∀ e ∈ X, ∀ k ∈ H, ∃ i ∈ Y, C (f e i).1 (f e i).2 ∧ price (f e i) = k)
    (hi : Y.Nonempty) (cost : B.card+g ≤ H.card)
    (bill : Y.card*q ≤ X.card*g) :
    ∃ P : Finset (Q × Q), ∃ i ∈ Y,
      (∀ p ∈ P, C p.1 p.2 ∧ ∃ e ∈ X, f e i = p) ∧ P.card = q ∧ ∀ p ∈ P, p ∉ B := by
  classical
  let R := fun e i ↦ C (f e i).1 (f e i).2 ∧ f e i ∉ B
  have enough : ∀ e ∈ X, g ≤ (Y.filter (R e)).card := by
    intro e he
    have sub : H \ B.image price ⊆ (Y.filter (R e)).image (fun i ↦ price (f e i)) := by
      intro k m
      obtain ⟨a,b⟩ := mem_sdiff.mp m
      obtain ⟨i,y,c,j⟩ := hit e he k a
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨y,c,fun z ↦ b (mem_image.mpr ⟨_,z,j⟩)⟩,j⟩
    have a := (card_le_card sub).trans card_image_le
    have b := card_le_card_sdiff_add_card (s:=H) (t:=B.image price)
    have c : (B.image price).card ≤ B.card := card_image_le
    omega
  have avg : ∑ _ ∈ Y, q ≤ ∑ i ∈ Y, (X.filter (fun e ↦ R e i)).card := by
    calc
      _ = Y.card*q := by simp
      _ ≤ X.card*g := bill
      _ = ∑ _ ∈ X, g := by simp
      _ ≤ ∑ e ∈ X, (Y.filter (R e)).card := sum_le_sum enough
      _ = _ := by simp only [card_filter]; rw [sum_comm]
  obtain ⟨i,mi,ge⟩ := exists_le_of_sum_le hi avg
  obtain ⟨Z,sub,sz⟩ := exists_subset_card_eq ge
  have info : ∀ e ∈ Z, e ∈ X ∧ C (f e i).1 (f e i).2 ∧ f e i ∉ B :=
    fun _ m ↦ mem_filter.mp (sub m)
  have ni : Set.InjOn (fun e ↦ f e i) ↑Z := by
    intro e me r mr eq
    exact inj.left _ (info _ me).1 _ (info _ mr).1 _ mi (congrArg Prod.fst eq)
  refine ⟨Z.image fun e ↦ f e i,i,mi,?_,(card_image_of_injOn ni).trans sz,?_⟩
  · intro p mp
    obtain ⟨e,m,rfl⟩ := mem_image.mp mp
    exact ⟨(info _ m).2.1,e,(info _ m).1,rfl⟩
  · intro p mp
    obtain ⟨e,m,rfl⟩ := mem_image.mp mp
    exact (info _ m).2.2

theorem labeled [Fintype Q] (inj : Injects X Y f)
    (hit : ∀ e ∈ X, ∀ k ∈ H, ∃ i ∈ Y, C (f e i).1 (f e i).2 ∧ price (f e i) = k)
    (hi : Y.Nonempty) (cost : Fintype.card Q*q+g ≤ H.card)
    (bill : Y.card*q ≤ X.card*g) (Z : Finset Q) :
    ∃ T : Finset (Q × Q × Q), Labeled C X Y f T ∧ T.card = Z.card*q ∧
       ∀ {a b z}, (a,b,z) ∈ T → z ∈ Z := by
  induction Z using Finset.induction_on with
  | empty =>
    obtain ⟨i,mi⟩ := hi
    exact ⟨∅,⟨by simp,by simp,fun _ ↦ ⟨i,mi,by simp⟩⟩,by simp,by simp⟩
  | @insert z Z hz ih =>
    obtain ⟨T,h,c,m⟩ := ih
    have paid : (pairs T).card + g ≤ H.card := by
      refine le_trans (Nat.add_le_add_right (le_trans card_image_le ?_) _) cost
      rw [c]
      exact Nat.mul_le_mul_right q (card_le_univ _)
    obtain ⟨P,i,mi,r,e,f⟩ := select _ inj hit hi paid bill
    have n : ∀ a b, (a,b,z) ∉ T := fun _ _ s ↦ hz (m s)
    refine ⟨add T z P,h.more mi r n f,?_,?_⟩
    · rw [card_add P n,c,e,card_insert_of_notMem hz,Nat.succ_mul]
    · intro a b u h
      rcases mem_add.mp h with h|⟨_,rfl⟩
      · exact mem_insert_of_mem (m h)
      · exact mem_insert_self _ _

#print axioms labeled

end Cerny156.Crossing
