/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideDuo206

/-!
# The orbit of the two centers forces a periodic endpoint in every later start
-/

@[expose] public section

namespace Cerny206.Wide

open Function

namespace Dial

variable {Q : Type*} {B : Dial Q} {x y z w r : Q}

theorem Start.sameTransient [Finite Q] (s : B.Start x y) (t : B.Start x z)
    (nx : x ∉ periodicPts B.F) (py : y ∈ periodicPts B.F) (pz : z ∈ periodicPts B.F) :
    y = z := by
  have aux (a b : Q) (g : B.Start x a) (f : B.Start x b)
      (p : a ∈ periodicPts B.F) (l : B.d x b ≤ B.d x a) : a = b := by
    obtain ⟨k,m⟩ := g.follow f l
    rcases m with ⟨r,u⟩|⟨_,r⟩
    · cases k with
      | zero => exact u
      | succ k => exact (nx (mem_periodicPts.mpr ⟨k+1,by omega,r⟩)).elim
    exact (nx (r ▸ peri_image p k)).elim
  rcases le_total (B.d x y) (B.d x z) with l|l
  · exact (aux _ _ t s pz l).symm
  exact aux _ _ s t py l

namespace Tail

variable {T : B.Tail} [Fintype Q] (S : T.Stars) (U : T.Duo r)

omit [Fintype Q] in
theorem Swap.low (h : T.Swap) {k : ℕ} (p : r = T.a ∨ r = T.c) :
    B.F^[k+1] r = T.a ∨ B.F^[k+1] r = T.b := by
  induction k with
  | zero =>
    rcases p with rfl|rfl
    · exact .inr T.prev
    exact .inr T.coll
  | succ k ih =>
    rw [iterate_succ_apply']
    rcases ih with e|e
    · rw [e]
      exact .inr T.prev
    rw [e]
    exact .inl h.au

include S U

theorem Duo.distinct : r ≠ T.h := by
  have t := S.swap.three S.size
  rcases U.base with rfl|rfl
  · exact T.a_ne T.pos le_rfl
  exact T.unequal le_rfl (by omega : 1 < T.t)

theorem Duo.initial : B.Start r T.h := by
  obtain ⟨x,y,g,l⟩ := B.has_start (U.distinct S)
  have cx : ¬ T.Leaf x ∧ ¬ T.Leaf y := by
    rcases g.sides with ⟨p,q⟩|⟨p,q⟩
    · exact ⟨Leaf.move_not U.root p, Leaf.move_not S.top q⟩
    exact ⟨Leaf.move_not S.top q, Leaf.move_not U.root p⟩
  apply l.replace
  rcases U.two _ cx.1 with a|a <;> rcases U.two _ cx.2 with b|b
  · exact (l.ne (a.trans b.symm)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  exact (l.ne (a.trans b.symm)).elim

theorem Duo.radial (s : B.Start x y) :
    Match x y r T.h ∨
    ((x = T.a ∨ x = T.b) ∨ y = T.a ∨ y = T.b) ∧ x ≠ T.h ∧ y ≠ T.h := by
  have h := U.initial S
  have hi : B.d x y ≤ B.d r T.h := by
    by_contra! gt
    obtain ⟨k,m⟩ := s.follow h gt.le
    cases k with
    | zero => exact gt.ne (B.equal_at m).symm
    | succ j =>
      rw [iterate_succ_apply',iterate_succ_apply'] at m
      exact m.back.right.elim (fun l ↦ T.omitTop _ l.symm) (fun l ↦ T.omitTop _ l.symm)
  obtain ⟨k,m⟩ := h.follow s hi
  cases k with
  | zero => exact .inl m.back
  | succ j =>
    have l := S.swap.low (k := j) U.base
    have off : x ≠ T.h ∧ y ≠ T.h := by
      rw [iterate_succ_apply',iterate_succ_apply'] at m
      rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨T.omitTop _,T.omitTop _⟩
      exact ⟨T.omitTop _,T.omitTop _⟩
    refine .inr ⟨?_,off⟩
    rcases m with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .inl l
    exact .inr l

theorem Duo.bIn : T.V T.b := by
  by_contra b
  have ca : ¬ T.Leaf T.c := by
    rcases S.pair with ⟨a,_⟩|⟨_,c⟩
    · obtain ⟨z,p,l⟩ := Leaf.other a T.c
      exact (b ⟨_,(S.aboveA a p l.symm).1⟩).elim
    exact c
  have ar : r = T.c := U.base.resolve_left fun e ↦ U.root
    (e.symm ▸ (S.across T.lastEdge).mpr ca)
  have no (z w : Q) (g : B.Start z w) (p : B.Along T.c z) (q : B.Along T.b w) : False := by
    have oz : ¬T.Leaf z := Leaf.move_not ca p
    have ow : ¬T.V w := fun v ↦ b (v.move q.symm)
    have wr : w ≠ r := fun e ↦ ow (e.symm ▸ Leaf.touch U.root)
    have wh : w ≠ T.h := fun e ↦ ow (e.symm ▸ Leaf.touch S.top)
    have wa : w ≠ T.a := fun e ↦ ow (e.symm ▸ T.va)
    rcases U.radial S g with m|⟨l,zh,_⟩
    · exact m.right.elim wr wh
    have e := ((U.two z oz).resolve_right zh).trans ar
    subst z
    have wb := (l.resolve_left fun v ↦ v.elim T.ac.symm T.bc.symm).resolve_left wa
    subst w
    have t := g.next (by rw [T.coll,S.swap.au]; exact S.swap.ab.symm)
    rw [T.coll,S.swap.au] at t
    exact (B.peri_no_start T.zero T.core).not_gt t
  obtain ⟨x,y,f,t⟩ := B.has_start T.bc.symm
  rcases f.sides with ⟨l,q⟩|⟨l,q⟩
  · exact no _ _ t l q
  exact no _ _ t.flip l q

theorem Duo.onlyOutside (nx : ¬ T.V x) (ny : ¬ T.V y) : x = y := by
  by_contra ne
  obtain ⟨a,b,g,l⟩ := B.has_start ne
  have never (v : T.V a ∨ T.V b) := (V.either g.symm v).elim nx ny
  have vr := Leaf.touch U.root
  have vh := Leaf.touch S.top
  have vb := U.bIn S
  apply never
  rcases U.radial S l with m|⟨k,_⟩
  · exact .inl (m.left.elim (fun e ↦ e.symm ▸ vr) (fun e ↦ e.symm ▸ vh))
  rcases k with (rfl|rfl)|rfl|rfl
  · exact .inl T.va
  · exact .inl vb
  · exact .inr T.va
  exact .inr vb

theorem Duo.allIn (x : Q) : T.V x := by
  by_contra nx
  have ax : x ≠ T.a := fun e ↦ nx (e.symm ▸ T.va)
  have bx : x ≠ T.b := fun e ↦ nx (e.symm ▸ U.bIn S)
  have low : x ∉ periodicPts B.F := by
    intro p
    rcases T.cases_core with f|f
    · exact S.swap.ab f.1
    exact (f.2.2 x p).elim ax bx
  have branch (z : Q) (v : T.V z) :
      ∃ w, B.Start x w ∧ B.Along z w ∧ w ∈ periodicPts B.F := by
    obtain ⟨a,b,r,h⟩ := B.has_start (show x ≠ z from fun e ↦ nx (e.symm ▸ v))
    have aux (a b : Q) (s : B.Start a b) (l : B.Along x a) (g : B.Along z b) :
        ∃ w, B.Start x w ∧ B.Along z w ∧ w ∈ periodicPts B.F := by
      have e := U.onlyOutside S nx (fun p ↦ nx (p.move l.symm))
      subst a
      refine ⟨b,s,g,?_⟩
      rcases U.radial S s with m | ⟨p,_⟩
      · rcases m.left with e|e
        · exact (nx (e.symm ▸ Leaf.touch U.root)).elim
        exact (nx (e.symm ▸ Leaf.touch S.top)).elim
      rcases p.resolve_left (fun d ↦ d.elim ax bx) with rfl|rfl
      · exact T.core
      exact T.zero
    rcases r.sides with ⟨l,g⟩|⟨l,g⟩
    · exact aux _ _ h l g
    exact aux _ _ h.flip l g
  obtain ⟨y,s,p,u⟩ := branch _ T.va
  obtain ⟨z,t,q,v⟩ := branch _ T.vc
  have eq := s.sameTransient t low u v
  subst z
  have ac := p.trans q.symm
  rcases S.pair with ⟨ca,lc⟩|⟨la,cc⟩
  · exact ca (lc.move ac.symm)
  exact cc (la.move ac)

end Tail
end Dial

#print axioms Dial.Tail.Duo.radial
#print axioms Dial.Tail.Duo.allIn

end Cerny206.Wide
