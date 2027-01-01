/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideSupport206

/-!
# The final orbit has a leaf adjacent to the omitted output
-/

@[expose] public section

namespace Cerny206.Wide

namespace Dial.Tail

variable {Q : Type*} {B : Dial Q} {T : B.Tail} {x y z w : Q}

theorem Leaf.other (l : ¬T.Leaf x) (y : Q) : ∃ z, T.K x z ∧ y ≠ z := by
  by_contra! h
  exact l fun u v a b ↦ (h u a).symm.trans (h v b)

theorem Swap.common [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (p : T.K T.b (B.F x)) : T.K T.a x ∧ T.K T.c x := by
  constructor
  · exact h.liftK n (by rwa [T.prev]) (fun m ↦ m.left.elim h.ab (T.a_ne (by decide) (T.two n)))
  exact h.liftK n (by rwa [T.coll]) (fun m ↦ m.left.elim T.bc.symm (T.cd n))

theorem Swap.triangle [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (l : T.K T.a x) (r : T.K T.c x) : x = T.h := by
  have same : B.Along T.a T.c := by
    by_contra q
    exact q (l.flip.together r.flip q)
  by_contra ne
  obtain ⟨z,e⟩ := h.preimage ne
  have bz : T.K T.b z := by
    apply h.liftK n
    · rwa [h.au,e]
    rintro (⟨_,g⟩|⟨g,_⟩)
    · exact r.ne T.ac ((T.fall_d n).symm.trans ((congrArg B.F g.symm).trans e))
    exact T.bd n g
  have dz : T.K T.d z := by
    apply h.liftK n
    · rwa [T.fall_d n,e]
    rintro (⟨g,_⟩|⟨_,g⟩)
    · exact T.bd n g.symm
    exact l.ne T.ac (h.au.symm.trans ((congrArg B.F g.symm).trans e))
  have az := (bz.same same)
  have ab : B.Along T.a T.b := by
    rcases bz.sides with g|g
    · exact g.1
    exact same.trans g.2
  obtain ⟨k,f⟩ := ab.trans az
  have zc := T.lastEdge.turn k
  have zx := l.turn k
  rw [f] at zc zx
  have nc := (B.turn_inj k).ne (r.ne T.ac)
  have choices (y : Q) (m : T.K y z) := zc.two same zx nc m.flip
  have edge := r.turn k
  apply h.miss n
  rcases choices _ bz with cb|xb <;> rcases choices _ dz with cd|xd
  · exact (T.bd n (cb.trans cd.symm)).elim
  · rwa [cb,xd]
  · rw [xb,cd]
    exact edge.flip
  exact (T.bd n (xb.trans xd.symm)).elim

theorem Swap.bNeighbor [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (r : T.K T.b x) : x = T.h := by
  by_contra ne
  obtain ⟨z,e⟩ := h.preimage ne
  have l := h.common n (x := z) (by rwa [e])
  have zh := h.triangle n l.1 l.2
  have same : B.Along T.a T.c := by
    by_contra g
    exact g (l.1.flip.together l.2.flip g)
  have ab : B.Along T.a T.b := by
    rcases r.sides with g|g
    · exact g.1
    exact same.trans g.2
  obtain ⟨y,g,q⟩ := T.lastEdge.migrate l.1 (l.2.ne T.ac) ab x
  have yh : y ≠ T.h := by
    rintro eq
    rw [eq,←zh] at g
    exact (l.1.flip.two same l.2.flip T.ac g.flip).elim h.ab.symm T.bc
  obtain ⟨w,f⟩ := h.preimage yh
  have p := h.common n (x := w) (by rwa [f])
  have wh := h.triangle n p.1 p.2
  exact q (e.symm.trans ((congrArg B.F (zh.trans wh.symm)).trans f))

theorem Swap.leaf_b [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q) : T.Leaf T.b :=
  fun _ _ g r ↦ (h.bNeighbor n g).trans (h.bNeighbor n r).symm

theorem Swap.tip [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q) :
    ∃ x, T.Leaf x ∧ T.K x T.h := by
  by_cases b : T.V T.b
  · obtain ⟨z,p⟩ := b
    exact ⟨T.b,h.leaf_b n,by rwa [h.bNeighbor n p] at p⟩
  by_contra no
  have aux (i : ℕ) (lo : 2 ≤ i) (lt : i < T.t) (vi : T.V (T.p i)) :
      T.V (T.p (i+1)) := by
    obtain ⟨y,r⟩ := vi
    have e : ∃ z, T.K (T.p i) z ∧ z ≠ T.h := by
      by_cases yH : y = T.h
      · subst y
        obtain ⟨z,p,q⟩ := Leaf.other (fun leaf ↦ no ⟨_,leaf,r⟩) T.h
        exact ⟨z,p,q.symm⟩
      exact ⟨y,r,yH⟩
    obtain ⟨z,g,q⟩ := e
    obtain ⟨w,f⟩ := h.preimage q
    have pre : T.K (B.F (T.p (i+1))) (B.F w) := by rwa [f,T.step lt]
    exact ⟨w,h.liftK n pre fun m ↦ m.left.elim
      (T.unequal lt (by omega : 0 < i+1)).symm (T.unequal lt (by omega : 2 < i+1)).symm⟩
  apply h.notAlmost n b
  intro x xb
  rcases h.all x with rfl | ⟨i,hi,rfl⟩
  · exact T.va
  by_cases small : i < 2
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact (xb rfl).elim
    exact T.vc
  have large : 2 ≤ i := by omega
  clear xb small
  induction i, large using Nat.le_induction with
  | base => exact (h.either n).resolve_left b
  | succ i lo ih => exact aux i lo hi (ih (by omega))

theorem Swap.leaf [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q) :
    T.Leaf T.a ∨ T.Leaf T.c := by
  obtain ⟨x,l,r⟩ := h.tip n
  rcases (show T.V x from ⟨_,r⟩).cases with a|c
  · exact .inl (l.move a.symm)
  exact .inr (l.move c.symm)

end Dial.Tail

#print axioms Dial.Tail.Swap.tip
#print axioms Dial.Tail.Swap.leaf

end Cerny206.Wide
