/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideMatching206

/-!
# All nontrivial components would be two-leaf stars
-/

@[expose] public section

namespace Cerny206.Wide

namespace Dial.Tail

variable {Q : Type*} {B : Dial Q} {T : B.Tail} {x y z w r s : Q}

/-- Conditions available after the matching case has been excluded. -/
structure Stars (T : B.Tail) [Fintype Q] : Prop where
  swap : T.Swap
  size : 5 ≤ Fintype.card Q

theorem Leaf.touch (l : ¬T.Leaf x) : T.V x := by
  obtain ⟨z,p,_⟩ := Leaf.other l x
  exact ⟨_,p⟩

theorem Leaf.move_not [Finite Q] (l : ¬T.Leaf x) (r : B.Along x y) : ¬ T.Leaf y :=
  fun h ↦ l (h.move r.symm)

/-- The indicated center has exactly two neighbors. -/
def Two (T : B.Tail) (x : Q) : Prop :=
  ∃ y z, y ≠ z ∧ T.K x y ∧ T.K x z ∧ ∀ w, T.K x w → w = y ∨ w = z

theorem Two.move [Finite Q] (t : T.Two x) (r : B.Along x y) : T.Two y := by
  obtain ⟨i,rfl⟩ := r
  obtain ⟨a,b,ab,p,q,all⟩ := t
  refine ⟨_,_,(B.turn_inj i).ne ab,p.turn i,q.turn i,?_⟩
  intro w g
  obtain ⟨v,ev⟩ := Finite.surjective_of_injective (B.turn_inj i) w
  subst w
  obtain ⟨j,l,f⟩ := B.rewind i x v
  have h := g.turn j
  rw [l,f] at h
  exact (all v h).imp (congrArg (B.turn i)) (congrArg (B.turn i))

theorem Two.cover (t : T.Two x) (p : T.K x y) (q : T.K x z) (ne : y ≠ z)
    (g : T.K x w) : w = y ∨ w = z := by
  obtain ⟨a,b,_,_,_,f⟩ := t
  rcases f _ p with l|l <;> rcases f _ q with r|r
  · exact (ne (l.trans r.symm)).elim
  · rw [l,r]
    exact f _ g
  · rw [l,r]
    exact (f _ g).symm
  exact (ne (l.trans r.symm)).elim

namespace Stars

variable [Fintype Q] (S : T.Stars)

include S

theorem pair : (¬ T.Leaf T.a ∧ T.Leaf T.c) ∨ (T.Leaf T.a ∧ ¬ T.Leaf T.c) := by
  rcases S.swap.leaf S.size with a|c
  · exact .inr ⟨a,fun p ↦ S.swap.noMatching S.size ⟨a,p⟩⟩
  exact .inl ⟨fun p ↦ S.swap.noMatching S.size ⟨p,c⟩,c⟩

theorem across (r : T.K x y) : T.Leaf x ↔ ¬ T.Leaf y := by
  have bad (p : T.Leaf x) (q : T.Leaf y) : False := by
    apply S.swap.noMatching S.size
    rcases r.symm.sides with f | f
    · exact ⟨p.move f.1,q.move f.2⟩
    exact ⟨q.move f.2,p.move f.1⟩
  refine ⟨fun p q ↦ bad p q,fun q ↦ ?_⟩
  rcases S.swap.leaf S.size with a|c
  · rcases r.sides with f|f
    · exact a.move f.1
    exact (q (a.move f.1)).elim
  rcases r.sides with f|f
  · exact (q (c.move f.2)).elim
  exact c.move f.2

theorem top : ¬ T.Leaf T.h := by
  obtain ⟨v,l,p⟩ := S.swap.tip S.size
  exact (S.across p).mp l

theorem along (cx : ¬ T.Leaf x) (cy : ¬ T.Leaf y) : B.Along x y := by
  have xv := (Leaf.touch cx).cases
  have yv := (Leaf.touch cy).cases
  rcases S.pair with ⟨_,c⟩|⟨a,_⟩
  · exact (xv.resolve_right fun p ↦ cx (c.move p)).symm.trans
      (yv.resolve_right fun p ↦ cy (c.move p))
  exact (xv.resolve_left fun p ↦ cx (a.move p)).symm.trans
    (yv.resolve_left fun p ↦ cy (a.move p))

theorem lift {i : ℕ} (lo : 2 ≤ i) (lt : i < T.t) (big : ¬ T.Leaf (T.p i))
    (r : T.K (T.p i) x) : ∃ z, B.F z = x ∧ T.K (T.p (i+1)) z := by
  have ne : x ≠ T.h := by
    rintro rfl
    exact S.top ((S.across r.flip).mpr big)
  obtain ⟨z,e⟩ := S.swap.preimage ne
  refine ⟨z,e,S.swap.liftK S.size ?_ ?_⟩
  · rwa [e,T.step lt]
  exact fun m ↦ m.left.elim (T.unequal lt (by omega : 0 < i+1)).symm
    (T.unequal lt (by omega : 2 < i+1)).symm

theorem push {i : ℕ} (lo : 2 ≤ i) (lt : i < T.t) (big : ¬ T.Leaf (T.p i)) :
    ¬ T.Leaf (T.p (i+1)) := by
  intro small
  apply big
  intro u v p q
  obtain ⟨w,l,f⟩ := S.lift lo lt big p
  obtain ⟨z,r,g⟩ := S.lift lo lt big q
  exact l.symm.trans ((congrArg B.F (small f g)).trans r)

theorem run {i j : ℕ} (lo : 2 ≤ i) (ij : i ≤ j) (hi : j ≤ T.t)
    (big : ¬ T.Leaf (T.p i)) : ¬ T.Leaf (T.p j) := by
  induction j, ij using Nat.le_induction with
  | base => exact big
  | succ j l ih => exact S.push (by omega) hi (ih (by omega))

theorem aboveA (big : ¬ T.Leaf T.a) (r : T.K T.a x) (xc : x ≠ T.c) :
    T.K T.b T.h ∧ B.F T.h = x := by
  have ne : x ≠ T.h := by
    rintro rfl
    exact S.top ((S.across r.flip).mpr big)
  obtain ⟨z,e⟩ := S.swap.preimage ne
  have bz : T.K T.b z := by
    apply S.swap.liftK S.size
    · rwa [S.swap.au,e]
    rintro (⟨_,l⟩ | ⟨l,_⟩)
    · exact xc (e.symm.trans ((congrArg B.F l).trans (T.fall_d S.size)))
    exact T.bd S.size l
  have zh := S.swap.bNeighbor S.size bz
  rw [zh] at bz e
  exact ⟨bz,e⟩

theorem aboveC (big : ¬ T.Leaf T.c) (r : T.K T.c x) (xa : x ≠ T.a) :
    ∃ z, T.K T.d z ∧ B.F z = x := by
  have ne : x ≠ T.h := by
    rintro rfl
    exact S.top ((S.across r.flip).mpr big)
  obtain ⟨z,e⟩ := S.swap.preimage ne
  refine ⟨z,S.swap.liftK S.size ?_ ?_,e⟩
  · rwa [T.fall_d S.size,e]
  rintro (⟨l,_⟩ | ⟨_,l⟩)
  · exact T.bd S.size l.symm
  exact xa (e.symm.trans ((congrArg B.F l).trans S.swap.au))

theorem leafD (big : ¬ T.Leaf T.c) : T.Leaf T.d := by
  by_contra no
  obtain ⟨x,r,ne⟩ := Leaf.other big T.a
  have small := (S.across r.flip).mpr big
  obtain ⟨i,hi,eq⟩ := (S.swap.all x).resolve_left ne.symm
  subst x
  have three := S.swap.three S.size
  by_cases l : i < 2
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact T.unequal le_rfl (by omega : 1 < T.t) (S.swap.bNeighbor S.size r.flip)
    exact big small
  exact S.run le_rfl (show 2 ≤ i by omega) hi no small

theorem two (big : ¬ T.Leaf x) : T.Two x := by
  rcases S.pair with ⟨ca,_⟩|⟨_,cc⟩
  · obtain ⟨z,r,ne⟩ := Leaf.other ca T.c
    have t : T.Two T.a := by
      refine ⟨_,_,ne,T.lastEdge,r,fun w e ↦ ?_⟩
      by_cases wc : w = T.c
      · exact .inl wc
      exact .inr ((S.aboveA ca e wc).2.symm.trans (S.aboveA ca r ne.symm).2)
    exact t.move (S.along ca big)
  obtain ⟨z,r,ne⟩ := Leaf.other cc T.a
  obtain ⟨u,p,f⟩ := S.aboveC cc r ne.symm
  have t : T.Two T.c := by
    refine ⟨_,_,ne,T.lastEdge.flip,r,fun w e ↦ ?_⟩
    by_cases wa : w = T.a
    · exact .inl wa
    obtain ⟨v,q,g⟩ := S.aboveC cc e wa
    exact .inr (g.symm.trans ((congrArg B.F (S.leafD cc q p)).trans f))
  exact t.move (S.along cc big)

end Stars
end Dial.Tail

#print axioms Dial.Tail.Stars.two

end Cerny206.Wide
