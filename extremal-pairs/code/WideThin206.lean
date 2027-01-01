/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideLeaf206

/-!
# A terminal matching has exactly two edges
-/

@[expose] public section

namespace Cerny206.Wide

namespace Dial.Tail

variable {Q : Type*} {B : Dial Q} {T : B.Tail} {x y z w r s : Q}

def Thin (T : B.Tail) : Prop := T.Leaf T.a ∧ T.Leaf T.c

theorem Thin.every [Finite Q] (g : T.Thin) (x : Q) : T.Leaf x := by
  intro y z r s
  have v : T.V x := ⟨_,r⟩
  rcases v.cases with e|e
  · exact g.1.move e r s
  exact g.2.move e r s

theorem Thin.partner [Fintype Q] (g : T.Thin) (h : T.Swap) (n : 5 ≤ Fintype.card Q) :
    T.L T.a T.e ∨ T.L T.c T.e := by
  have t := h.three n
  rcases h.one n with (p|p)|(p|p)
  · exact (T.unequal t (by decide : 1 < 3) (g.1 T.lastEdge p)).elim
  · exact .inl p
  · exact (T.a_ne (by decide : 0 < 3) t (g.2 T.lastEdge.flip p)).elim
  exact .inr p

theorem Thin.rim [Fintype Q] (g : T.Thin) (h : T.Swap) (n : 5 ≤ Fintype.card Q) :
    T.K T.b T.h ∨ (¬ T.V T.b ∧ T.K T.d T.h) := by
  by_cases b : T.V T.b
  · obtain ⟨x,r⟩ := b
    exact .inl (by rwa [h.bNeighbor n r] at r)
  have e : ¬ T.V T.e := by
    intro m
    rcases g.partner h n with f|f
    · exact b (V.implies f.symm T.va m).1
    exact b (V.implies f.symm T.vc m).1
  obtain ⟨z,k⟩ := (h.either n).resolve_left b
  refine .inr ⟨b,?_⟩
  suffices eq : z = T.h by rwa [eq] at k
  by_contra ne
  obtain ⟨w,f⟩ := h.preimage ne
  have pre : T.K (B.F T.e) (B.F w) := by rw [f,T.step (show 2 < T.t from h.three n)]; exact k
  exact (h.exposed n pre e).left.elim (T.unequal (h.three n) (by decide : 0 < 3)).symm
    (T.unequal (h.three n) (by decide : 2 < 3)).symm

theorem Thin.push [Fintype Q] (g : T.Thin) (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (shape : s = T.b ∨ s = T.d) (edge : T.K s T.h)
    {i : ℕ} (lo : 2 ≤ i) (it : i ≤ T.t) (vi : T.V (T.p i)) (off : T.p i ≠ s)
    (lt : i < T.t) : False := by
  obtain ⟨y,r⟩ := vi
  have yh : y ≠ T.h := by
    rintro rfl
    exact off (g.every _ r.flip edge.flip)
  obtain ⟨w,f⟩ := h.preimage yh
  have v : T.K (T.p (i+1)) w := by
    apply h.liftK n
    · rwa [f,T.step lt]
    exact fun m ↦ m.left.elim (T.unequal lt (by omega : 0 < i+1)).symm
      (T.unequal lt (by omega : 2 < i+1)).symm
  have away : T.p (i+1) ≠ s := by
    rcases shape with e|e
    · exact fun k ↦ T.unequal lt (by omega : 0 < i+1) (e.symm.trans k.symm)
    exact fun k ↦ T.unequal lt (by omega : 2 < i+1) (e.symm.trans k.symm)
  rcases (show i+1 ≤ T.t from lt).eq_or_lt with top|next
  · have eq : T.p (i+1) = T.h := congrArg T.p top
    rw [eq] at v
    have ws := g.every _ v edge.flip
    rw [ws] at f
    rcases shape with E|E
    · have ya := f.symm.trans ((congrArg B.F E).trans h.au)
      rw [ya] at r
      exact T.unequal it (show 1 < i by omega) (g.1 T.lastEdge r.flip)
    have yc := f.symm.trans ((congrArg B.F E).trans (T.fall_d n))
    rw [yc] at r
    exact T.a_ne (show 0 < i by omega) it (g.2 T.lastEdge.flip r.flip)
  exact g.push h n shape edge (show 2 ≤ i+1 by omega) lt ⟨w,v⟩ away next
termination_by T.t-i
decreasing_by omega

theorem Thin.cover [Fintype Q] (g : T.Thin) (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (shape : s = T.b ∨ s = T.d) (guard : T.V T.b → T.b = s) (edge : T.K s T.h)
    (vx : T.V x) : x = T.a ∨ x = T.c ∨ x = s ∨ x = T.h := by
  rcases h.all x with rfl|⟨i,hi,rfl⟩
  · exact .inl rfl
  by_cases small : i < 2
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact .inr (.inr (.inl (guard vx)))
    exact .inr (.inl rfl)
  by_cases eq : T.p i = s
  · exact .inr (.inr (.inl eq))
  rcases hi.eq_or_lt with t|l
  · exact .inr (.inr (.inr (congrArg T.p t)))
  exact (g.push h n shape edge (by omega) hi vx eq l).elim

structure Frame (T : B.Tail) (s r : Q) : Prop where
  keys : Match s r T.b T.d
  sh : T.K s T.h
  out : ¬ T.V r
  cover : ∀ x, T.V x → x = T.a ∨ x = T.c ∨ x = s ∨ x = T.h

theorem Thin.frame [Fintype Q] (g : T.Thin) (h : T.Swap) (n : 5 ≤ Fintype.card Q) :
    T.Frame T.b T.d ∨ T.Frame T.d T.b := by
  rcases g.rim h n with e|⟨b,e⟩
  · have cov (x) (v : T.V x) := g.cover h n (.inl rfl) (fun _ ↦ rfl) e v
    refine .inl ⟨.inl ⟨rfl,rfl⟩,e,?_,cov⟩
    intro vd
    have t := h.three n
    exact (cov _ vd).elim (T.a_ne (by decide) (T.two n)).symm fun m ↦
      m.elim (T.cd n).symm fun j ↦ j.elim (T.bd n).symm (T.unequal le_rfl t)
  exact .inr ⟨.inr ⟨rfl,rfl⟩,e,b,fun _ ↦ g.cover h n (.inr rfl) (fun v ↦ (b v).elim) e⟩

end Dial.Tail

#print axioms Dial.Tail.Thin.frame

end Cerny206.Wide
