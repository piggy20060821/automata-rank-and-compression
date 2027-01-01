/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideTail206

/-!
# Elementary geometry of an unordered pair orbit
-/

@[expose] public section

namespace Cerny206.Wide

namespace Dial

variable {Q : Type*} {B : Dial Q} {x y z w r s a b : Q}

theorem Along.agree (h : B.Along x y) {i j : ℕ} (e : B.turn i x = B.turn j x) :
    B.turn i y = B.turn j y := by
  obtain ⟨k,rfl⟩ := h
  rw [B.turn_comm i, B.turn_comm j,e]

theorem Along.fixed (h : B.Along x y) {k : ℕ} (e : B.turn k x = x) : B.turn k y = y :=
  h.agree (j := 0) e

theorem Ring.shared (h : B.Ring x y x z) (g : B.Along x y) (ne : y ≠ z) :
    ∃ k, B.turn k x = z ∧ B.turn k y = x := by
  obtain ⟨k,⟨l,r⟩ | ⟨l,r⟩⟩ := h
  · exact (ne ((g.fixed l).symm.trans r)).elim
  · exact ⟨k,l,r⟩

theorem Ring.same (h : B.Ring a b x y) [Finite Q] (s : B.Along a b) :
    B.Along x y := by
  rcases h.sides with ⟨l,r⟩ | ⟨l,r⟩
  · exact l.symm.trans (s.trans r)
  · exact r.symm.trans (s.symm.trans l)

theorem Ring.opposite (h : B.Ring a b x y) [Finite Q] (s : ¬B.Along a b) :
    ¬ B.Along x y := fun g ↦ s (h.symm.same g)

theorem Ring.together [Finite Q] (h : B.Ring a b x y) (f : B.Ring a b x z)
    (s : ¬ B.Along a b) : B.Along y z := by
  rcases (h.symm.trans f).sides with pair | pair
  · exact pair.2
  · exact (h.opposite s pair.2.symm).elim

theorem Ring.transfer [Finite Q] (h : B.Ring a b x y) (f : B.Ring a b x z)
    (w' : B.Ring a b y w) (s : ¬ B.Along a b) : B.Ring a b z w := by
  obtain ⟨k, ⟨l,r⟩ | ⟨l,r⟩⟩ := h.symm.trans f
  · have same := h.flip.together w' s
    have v := w'.turn k
    rwa [r,same.fixed l] at v
  · exact (h.opposite s (show B.Along y x from ⟨k,r⟩).symm).elim

theorem Ring.third [Finite Q] (h : B.Ring a b x y) (f : B.Ring a b x z)
    (g : B.Ring a b x w) (s : B.Along a b) (n : y ≠ z) (m : y ≠ w) : z = w := by
  obtain ⟨i,l,e⟩ := (h.symm.trans f).shared (h.same s) n
  obtain ⟨j,r,d⟩ := (h.symm.trans g).shared (h.same s) m
  exact l.symm.trans (((h.same s).symm.agree (e.trans d.symm)).trans r)

/-- Connectivity expressed by propagation of point predicates. -/
def Linked (B : Dial Q) (a b x y : Q) : Prop :=
  ∀ P : Q → Prop, (∀ r s, B.Ring a b r s → (P r ↔ P s)) → (P x ↔ P y)

theorem linked_refl (B : Dial Q) (a b x : Q) : B.Linked a b x x := fun _ _ ↦ Iff.rfl

theorem Ring.linked (h : B.Ring a b x y) : B.Linked a b x y := fun _ f ↦ f _ _ h

theorem Linked.trans (h : B.Linked a b x y) (g : B.Linked a b y z) :
    B.Linked a b x z := fun P f ↦ (h P f).trans (g P f)

theorem Linked.symm (h : B.Linked a b x y) : B.Linked a b y x :=
  fun P f ↦ (h P f).symm

theorem Linked.turn (h : B.Linked a b x y) (k : ℕ) :
    B.Linked a b (B.turn k x) (B.turn k y) :=
  fun P f ↦ h (fun z ↦ P (B.turn k z)) (fun _ _ e ↦ f _ _ (e.turn k))

theorem Linked.move (h : B.Linked a b x y) (g : B.Ring x y r s) :
    B.Linked a b r s := by
  obtain ⟨k,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := g
  · exact h.turn k
  · exact (h.turn k).symm

/-- A connected permutation edge orbit is supported everywhere. -/
def Spans (B : Dial Q) (a b : Q) := ∀ x y, B.Linked a b x y

theorem Spans.edge (h : B.Spans a b) (x : Q) : ∃ y, B.Ring a b x y := by
  have e := h a x (fun v ↦ ∃ w, B.Ring a b v w)
    (fun _ _ g ↦ ⟨fun _ ↦ ⟨_,g.flip⟩,fun _ ↦ ⟨_,g⟩⟩)
  exact e.mp ⟨b,B.ring_refl a b⟩

theorem Spans.full [Finite Q] (h : B.Spans a b) (s : B.Along a b) (x : Q) : B.Along a x := by
  obtain ⟨y,g⟩ := h.edge x
  rcases g.sides with v|v
  · exact v.1
  · exact s.trans v.2

theorem Spans.complete [Finite Q] (h : B.Spans a b) (s : ¬B.Along a b) {r : Q} :
    B.Ring a b a r ↔ B.Along b r := by
  constructor
  · intro f
    exact (B.ring_refl a b).together f s
  intro f
  let P (v : Q) := B.Ring a b a v ∨ ∃ w, B.Ring a b a w ∧ B.Ring a b v w
  have step (x y : Q) (g : B.Ring a b x y) (px : P x) : P y := by
    rcases px with xv | ⟨w,aw,xw⟩
    · exact .inr ⟨x,xv,g.flip⟩
    exact .inl ((xw.transfer g aw.flip s).flip)
  have pr := (h b r P (fun x y g ↦ ⟨step x y g,step y x g.flip⟩)).mp
    (.inl (B.ring_refl a b))
  rcases pr with z | ⟨w,aw,rw⟩
  · exact z
  exact (s ((aw.flip.together rw.flip s).trans f.symm)).elim

theorem Spans.other (h : B.Spans a b) (x y : Q)
    (z : Q) (zx : z ≠ x) (zy : z ≠ y)
    (same : ∀ w, B.Ring a b x w → w = y) : ∃ w, B.Ring a b y w ∧ w ≠ x := by
  by_contra! single
  let P (v : Q) := v = x ∨ v = y
  have step (r s : Q) (e : B.Ring a b r s) (p : P r) : P s := by
    rcases p with rfl|rfl
    · exact .inr (same _ e)
    · exact .inl (single _ e)
  exact ((h x z P (fun r s e ↦ ⟨step r s e,step s r e.flip⟩)).mp
    (.inl rfl)).elim zx zy

end Dial

#print axioms Dial.Spans.complete
#print axioms Dial.Ring.third

end Cerny206.Wide
