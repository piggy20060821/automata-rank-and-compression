/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideParts206

/-!
# The whole state set lies on the single tail path
-/

@[expose] public section

namespace Cerny206.Wide

namespace Dial

variable {Q : Type*} {B : Dial Q} {a b x y z w : Q}

theorem Ring.migrate (p : B.Ring a b x y) (q : B.Ring a b x z) (d : y ≠ z)
    (h : B.Along x w) (v : Q) : ∃ r, B.Ring a b w r ∧ v ≠ r := by
  obtain ⟨k,rfl⟩ := h
  by_cases e : v = B.turn k y
  · exact ⟨_,q.turn k,e ▸ (B.turn_inj k).ne d⟩
  exact ⟨_,p.turn k,e⟩

theorem Ring.two [Finite Q] (s : B.Along a b) (xy : B.Ring a b x y)
    (xz : B.Ring a b x z) (ne : y ≠ z) (p : B.Ring a b x w) : w = y ∨ w = z := by
  by_cases eq : y = w
  · exact .inl eq.symm
  exact .inr (xy.third xz p s ne eq).symm

theorem Spans.closed [Finite Q] (h : B.Spans a b) (s : B.Along a b) (P : Q → Prop)
    (ha : P a) (localH : ∀ x, P x → ∃ y z, P y ∧ P z ∧ B.Ring a b x y ∧ B.Ring a b x z ∧ y ≠ z)
    (w : Q) : P w := by
  have step (x y : Q) (r : B.Ring a b x y) (p : P x) : P y := by
    obtain ⟨i,j,pi,pj,ri,rj,ne⟩ := localH x p
    rcases ri.two s rj ne r with rfl|rfl
    · exact pi
    · exact pj
  exact (h a w P (fun x y r ↦ ⟨step x y r,step y x r.flip⟩)).mp ha

theorem Spans.noTriangle [Fintype Q] (h : B.Spans a b) (s : B.Along a b)
    (n : 5 ≤ Fintype.card Q) (ne : a ≠ b) (az : B.Ring a b a z)
    (bz : B.Ring a b b z) : False := by
  obtain ⟨x,xa,xb,xz,_⟩ := extra n a b z z
  let P (q : Q) := q = a ∨ q = b ∨ q = z
  have all := B.ring_refl a b
  have pa : P a := .inl rfl
  have pb : P b := .inr (.inl rfl)
  have pz : P z := .inr (.inr rfl)
  suffices hh : P x from hh.elim xa (fun t ↦ t.elim xb xz)
  refine h.closed s P pa ?_ x
  rintro q (rfl | rfl | rfl)
  · exact ⟨_,_,pb,pz,all,az,bz.ne ne⟩
  · exact ⟨_,_,pa,pz,all.flip,bz,az.ne ne⟩
  · exact ⟨_,_,pa,pb,az.flip,bz.flip,ne⟩

theorem Spans.noSquare [Fintype Q] (h : B.Spans a b) (s : B.Along a b)
    (n : 5 ≤ Fintype.card Q) (az : B.Ring a b a z) (bw : B.Ring a b b w)
    (zw : B.Ring a b z w) (aw : a ≠ w) (bz : b ≠ z) : False := by
  obtain ⟨x,xa,xb,xz,xw⟩ := extra n a b z w
  let P (q : Q) := q = a ∨ q = b ∨ q = z ∨ q = w
  have all := B.ring_refl a b
  have pa : P a := .inl rfl
  have pb : P b := .inr (.inl rfl)
  have pz : P z := .inr (.inr (.inl rfl))
  have pw : P w := .inr (.inr (.inr rfl))
  suffices hh : P x from hh.elim xa (fun t ↦ t.elim xb (fun u ↦ u.elim xz xw))
  refine h.closed s P pa ?_ x
  rintro q (rfl | rfl | rfl | rfl)
  · exact ⟨_,_,pb,pz,all,az,bz⟩
  · exact ⟨_,_,pa,pw,all.flip,bw,aw⟩
  · exact ⟨_,_,pa,pw,az.flip,zw,aw⟩
  · exact ⟨_,_,pb,pz,bw.flip,zw.flip,bz⟩

namespace Tail

variable {T : B.Tail}

theorem Still.line [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) : T.Line := by
  rcases h.alternatives n with g|g
  · exact g
  have s := h.same n
  have span := h.connected n
  have bd : T.Road T.b T.d := h.star n g (T.two n)
  have bc := B.ring_refl T.b T.c
  have upper : T.t ≤ 2 := by
    by_contra! lt
    have be := h.star n g (show 2 < T.t by omega)
    exact T.unequal lt (show 2 < 3 by decide)
      (bc.third bd be s (T.cd n) (T.unequal lt (by decide : 1 < 3)))
  obtain ⟨w,cw,bw⟩ := bc.migrate bd (T.cd n) s T.b
  have dw : T.d ≠ w := by
    rintro rfl
    exact span.noTriangle s n T.bc bd cw
  have far : T.Outside w := by
    intro i it
    have l : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases l with rfl|rfl|rfl
    · exact bw.symm
    · exact (cw.ne T.bc).symm
    · exact dw.symm
  have lift : T.Road T.d w := by
    apply h.fan_lift n g
    · rwa [T.fall_d n,far.fixed h]
    exact fun m ↦ m.right.elim far.nc (far.nd n)
  exact (span.noSquare s n bd cw lift bw (T.cd n)).elim

theorem Still.neighbor [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q)
    (z : Q) (bz : T.Road T.b z) (cz : T.c ≠ z) : z = T.h := by
  by_cases hl : ∃ i ≤ T.t, z = T.p i
  · obtain ⟨i,it,rfl⟩ := hl
    rcases it.eq_or_lt with eq|lt
    · exact congrArg T.p eq
    have ii : 1 < i := by
      by_contra! small
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact (bz.ne T.bc rfl).elim
      exact (cz rfl).elim
    have l : T.Road (T.p i) (T.p (i-1)) := by
      have e := (h.path n (h.line n) (show i-1 < T.t by omega)).flip
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at e
    have r := h.path n (h.line n) lt
    have neq := T.unequal lt (show i-1 < i+1 by omega)
    rcases l.two (h.same n) r neq bz.flip with m|m
    · exact (T.unequal (by omega : i-1 ≤ T.t) (by omega : 0 < i-1) m).elim
    exact (T.unequal lt (by omega : 0 < i+1) m).elim
  have far : T.Outside z := fun i it e ↦ hl ⟨i,it,e⟩
  have r : T.Road T.c z := by
    apply h.line_lift n (h.line n)
    · rwa [T.coll,far.fixed h]
    exact fun m ↦ m.right.elim far.nb (far.nd n)
  exact ((h.connected n).noTriangle (h.same n) n T.bc bz r).elim

theorem Still.close [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) :
    T.Road T.b T.h := by
  have cd := h.path n (h.line n) (T.two n)
  obtain ⟨z,bz,cz⟩ := (B.ring_refl T.b T.c).flip.migrate cd (T.bd n)
    (h.same n).symm T.c
  rwa [h.neighbor n z bz cz] at bz

theorem Still.covers [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) (x : Q) :
    ∃ i ≤ T.t, x = T.p i := by
  have two := T.two n
  let P (v : Q) := ∃ i ≤ T.t, v = T.p i
  have pb : P T.b := ⟨0,Nat.zero_le _,rfl⟩
  have ph : P T.h := ⟨T.t,le_rfl,rfl⟩
  refine (h.connected n).closed (h.same n) P pb ?_ x
  rintro y ⟨i,it,rfl⟩
  by_cases zero : i = 0
  · subst i
    exact ⟨_,_,⟨1,T.pos,rfl⟩,ph,B.ring_refl T.b T.c,h.close n,
      T.unequal le_rfl (show 1 < T.t by omega)⟩
  have l : T.Road (T.p i) (T.p (i-1)) := by
    have e := (h.path n (h.line n) (show i-1 < T.t by omega)).flip
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at e
  have pl : P (T.p (i-1)) := ⟨i-1,by omega,rfl⟩
  rcases it.eq_or_lt with eq|lt
  · subst i
    exact ⟨_,_,pb,pl,(h.close n).flip,l,T.unequal (by omega : T.t-1 ≤ T.t)
      (by omega : 0 < T.t-1)⟩
  exact ⟨_,_,pl,⟨i+1,lt,rfl⟩,l,h.path n (h.line n) lt,T.unequal lt (by omega : i-1 < i+1)⟩

end Tail
end Dial

#print axioms Dial.Tail.Still.covers

end Cerny206.Wide
