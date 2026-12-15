/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Ordered117

/-!
# One common pair of endpoint colours and one common pair of representative colours
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d m n D : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}
    {L R : ℕ → Q}
    {G : Paint Q d} {f : Q → Fin n} {B : Fin d × Fin d} {D' : Fin n × Fin n}
    {Xl Xr : ℕ → Q}

def fibre (Y : Finset Q) (f : Q → Fin n) (a : Fin n) := Y.filter fun x ↦ f x = a

def board (Y : Finset Q) (f : Q → Fin n) (c : Fin n × Fin n) : Finset (Q ⊕ Q) :=
  ((fibre Y f c.1).image Sum.inl) ∪ ((fibre Y f c.2).image Sum.inr)

structure Channel (E : ℕ → Finset Q) (N : ℕ → Q → Finset Q) (K : ℕ → ℕ)
    (C : ℕ → Finset Q) (I J : Finset ℕ) (Y : Finset Q)
    (L R : ℕ → Q) (k h : ℕ) (G : Paint Q d) (f : Q → Fin n)
    (B : Fin d × Fin d) (D' : Fin n × Fin n) : Prop where
  H : Slice E N K C I Y L R k h
  sub : J ⊆ I
  clean : ∀ i ∈ J, Clean E N C I Y L R k G i
  fix : ∀ i ∈ J, tag L R G i = B
  allow : ∀ i ∈ J, D' ∈ menu Y (N i) (C i) G f (L i) (R i)

theorem Channel.assign (W : Channel E N K C I J Y L R k h G f B D') (mi : i ∈ J) :
    ∃ x y, x ∈ N i (L i) ∧ f x=D'.1 ∧ y ∈ N i (R i) ∧ f y=D'.2 ∧
      liftPair x y ⊆ board Y f D' := by
  obtain ⟨l,r⟩ := mem_product.mp (W.allow i mi)
  obtain ⟨x,hx,cx⟩ := slot_get l
  obtain ⟨y,hy,cy⟩ := slot_get r
  have u := W.sub mi
  have t := W.H.chain
  have mx := t.stays _ u _ (t.ground _ u (W.H.left u)) hx
  have my := t.stays _ u _ (t.ground _ u (W.H.right u)) hy
  exact ⟨x,y,hx,cx,hy,cy,insert_subset
    (mem_union_left _ (mem_image_of_mem _ (show x ∈ fibre Y f D'.1 from mem_filter.mpr ⟨mx,cx⟩)))
    (singleton_subset_iff.mpr (mem_union_right _ (mem_image_of_mem _
      (show y ∈ fibre Y f D'.2 from mem_filter.mpr ⟨my,cy⟩))))⟩

theorem Channel.transfer (W : Channel E N K C I J Y L R k h G f B D')
    (mi : i ∈ J) (mj : j ∈ J) (le : j≤i) (ax : x ∈ N j (L j)) (cx : f x=D'.1)
    (ay : y ∈ N j (R j)) (cy : f y=D'.2) (b : liftPair x y ⊆ board Y f D') :
    (liftPair x y ⊆ liftSide (board Y f D') (C i) ↔ E j ⊆ C i) ∧
    (Disjoint (liftPair x y) (liftSide (board Y f D') (C i)) ↔ Disjoint (E j) (C i)) := by
  obtain ⟨l,r⟩ := mem_product.mp (W.allow i mi)
  have col := (W.fix i mi).trans (W.fix j mj).symm
  have u := W.sub mj
  have t := W.H.chain
  rw [W.H.ends _ u]
  exact lift_sides b
    (signs l (t.ground _ u (W.H.left u)) (congrArg Prod.fst col) (t.nested j i le _ ax) cx)
    (signs r (t.ground _ u (W.H.right u)) (congrArg Prod.snd col) (t.nested j i le _ ay) cy)

theorem Channel.fresh (W : Channel E N K C I J Y L R k h G f B D')
    (mi : i ∈ J) (mj : j ∈ J) (lt : j<i) : ¬E j ⊆ C i := by
  intro e
  have m : j ∈ bins (positive E (earlier I i) (C i)) L R G i :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨W.sub mj,lt⟩,e⟩,
      (W.fix _ mi).trans (W.fix _ mj).symm⟩
  exact Nat.ne_of_gt (card_pos.mpr ⟨j,m⟩) (W.clean _ mi).fresh

theorem Channel.count (W : Channel E N K C I J Y L R k h G f B D')
    (pd : 0<d) (cap : k ≤ d*(p*p)) :
    J.card ≤ (p+2)*(board Y f D').card := by
  by_cases non : Nonempty Q
  case neg =>
    have e : J = ∅ := eq_empty_of_forall_notMem fun i _ ↦ non ⟨L i⟩
    simp [e]
  choose! Xl Xr ax cx ay cy b using fun i (mi : i ∈ J) ↦ W.assign mi
  let P := fun j ↦ liftPair (Xl j) (Xr j)
  let A := fun i ↦ liftSide (board Y f D') (C i)
  have ts (i : ℕ) (mi : i ∈ J) (j : ℕ) (mj : j ∈ J) (l : j≤i) :
      (P j ⊆ A i ↔ E j ⊆ C i) ∧ (Disjoint (P j) (A i) ↔ Disjoint (E j) (C i)) :=
    W.transfer mi mj l (ax _ mj) (cx _ mj) (ay _ mj) (cy _ mj) (b _ mj)
  apply positive_first (P:=P) (A:=A) (d:=p+1) b (fun j _ ↦ by simp [P,liftPair])
    (fun _ _ ↦ filter_subset ..)
  · intro i mi
    exact (ts i mi i mi le_rfl).1.mpr (W.H.chain.pivot _ (W.sub mi))
  · intro i mi j mj l e
    exact W.fresh mi mj l ((ts i mi j mj l.le).1.mp e)
  intro i mi
  have inc : inside P (earlier J i) (A i) ⊆ bins (inside E (earlier I i) (C i)) L R G i := by
    intro j h
    obtain ⟨u,v⟩ := mem_filter.mp h
    obtain ⟨mj,l⟩ := mem_filter.mp u
    have c := ts i mi j mj l.le
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨W.sub mj,l⟩,v.imp c.1.mp c.2.mp⟩,
      (W.fix _ mi).trans (W.fix _ mj).symm⟩
  have le := (card_le_card inc).trans
    (Nat.le_of_mul_le_mul_left ((W.clean i mi).budget.trans cap) pd)
  nlinarith
#print axioms Channel.count

end Cerny117
