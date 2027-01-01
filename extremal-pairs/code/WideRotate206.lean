/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideClose206

/-!
# The genuine letters are forced on the reconstructed cycle
-/

@[expose] public section

namespace Cerny206.Wide

/-- A precise cyclic listing of the original states and the actual neighboring fold. -/
def CernyTable {Q : Type*} (u f : Q → Q) : Prop :=
  ∃ (t : ℕ) (p : ℕ → Q),
    (∀ x, ∃ i ≤ t, x = p i) ∧ (∀ i j, i ≤ t → j ≤ t → p i = p j → i = j) ∧
    (∀ i < t, u (p i) = p (i+1)) ∧ u (p t) = p 0 ∧
    (∀ i < t, f (p i) = p i) ∧ f (p t) = p 0

namespace Dial.Tail

variable {Q : Type*} {B : Dial Q} {T : B.Tail} {x y : Q} {i j : ℕ}

/-- Prices along the polygon, omitting its closing edge. -/
def price (T : B.Tail) (i : ℕ) := B.d (T.p i) (T.p (i+1))

theorem Still.long [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) : 4 ≤ T.t :=
  T.cover_small n (h.covers n)

theorem Still.falls [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q)
    (it : i+1 < T.t) : T.price (i+1) < T.price i := by
  have r := h.path n (h.line n) it
  have ne : ¬ Match (T.p (i+1)) (T.p (i+2)) T.b T.c := by
    rintro (⟨l,_⟩ | ⟨_,g⟩)
    · exact T.unequal (by omega : i+1 ≤ T.t) (by omega : 0 < i+1) l.symm
    · exact T.unequal it (by omega : 0 < i+2) g.symm
  have e : ¬ B.Start (T.p (i+1)) (T.p (i+2)) := fun g ↦ ne (g.unique h.first r.symm)
  unfold Start at e
  rw [T.step (by omega : i < T.t),T.step it] at e
  have neq : T.price (i+1) ≠ T.price i := by
    intro eq
    have m := B.sep (T.unequal it (by omega : i+1 < i+2)) eq
    exact m.right.elim (T.unequal it (by omega : i < i+2)).symm
      (T.unequal it (by omega : i+1 < i+2)).symm
  exact lt_of_le_of_ne (Nat.le_of_not_lt e) neq

theorem Still.prices [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q)
    (jt : j < T.t) (ij : i < j) : T.price j < T.price i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (show i ≤ j by omega).eq_or_lt with rfl | l
    · exact h.falls n jt
    exact (h.falls n jt).trans (ih (by omega) l)

theorem Still.noSwap [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q)
    (xy : B.u x = y) (yx : B.u y = x) : False := by
  obtain ⟨z,zx,zy,_,_⟩ := extra n x y x y
  obtain ⟨k,ek⟩ := (h.full n x).symm.trans (h.full n z)
  have steps (j : ℕ) : B.turn j x = x ∨ B.turn j x = y := by
    induction j with
    | zero => exact .inl rfl
    | succ j ih =>
      have e : B.turn (j+1) x = B.u (B.turn j x) := Function.iterate_succ_apply' B.u j x
      rw [e]
      rcases ih with l|l
      · exact .inr ((congrArg B.u l).trans xy)
      · exact .inl ((congrArg B.u l).trans yx)
  have v := steps k
  rw [ek] at v
  exact v.elim zx zy

theorem Still.earliest [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q)
    (jt : j < T.t) (price : B.d (B.u T.b) (B.u T.c) = T.price j) : j ≤ 1 := by
  by_contra! lt
  have a := h.prices n jt lt
  have b : T.price 1 < T.price 0 := h.falls n (T.two n)
  have c : T.price 0 ≤ T.price j + 1 := price ▸ B.forward T.b T.c
  omega

theorem Still.noBack [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q)
    (back : B.u T.b = T.h) (rev : B.u T.c = T.b) : False := by
  have r : T.Road (B.u T.c) (B.u T.d) := (h.path n (h.line n) (T.two n)).turn 1
  rw [rev] at r
  have two := T.two n
  have bh := h.close n
  have u : B.u T.d = T.c := by
    rcases (B.ring_refl T.b T.c).two (h.same n) bh
        (T.unequal le_rfl (show 1 < T.t by omega)) r with e | e
    · exact e
    exact (T.bd n (B.u.injective (back.trans e.symm))).elim
  have eq := h.first.before
  rw [T.coll,h.stays,B.zero,← rev,B.u.symm_apply_apply] at eq
  have l : B.u.symm T.c = T.d := by rw [← u,B.u.symm_apply_apply]
  rw [l] at eq
  have big := h.long n
  have le : T.price 2 < T.price 1 := h.falls n (by omega : 2 < T.t)
  have pos := B.pos (T.unequal (show 3 ≤ T.t by omega) (show 2 < 3 by decide))
  change T.price 1 = 0 + 1 at eq
  change 0 < T.price 2 at pos
  omega

theorem Still.forward [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) :
    B.u T.b = T.c := by
  have t := h.long n
  obtain ⟨i,hi,e⟩ := h.covers n (B.u T.b)
  by_cases zero : i = 0
  · subst i
    exact (h.noSwap n e e).elim
  by_cases one : i = 1
  · subst i
    exact e
  have r : T.Road (B.u T.b) (B.u T.c) := (B.ring_refl T.b T.c).turn 1
  rw [e] at r
  have l : T.Road (T.p i) (T.p (i-1)) := by
    have g := (h.path n (h.line n) (show i-1 < T.t by omega)).flip
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at g
  have no : B.u T.c ≠ T.p (i-1) := by
    intro g
    have bound := h.earliest n (show i-1 < T.t by omega) (by
      unfold price
      rw [e,g,Nat.sub_add_cancel (by omega : 1 ≤ i),B.flip])
    have self : B.u T.c = T.c := by rwa [show i-1 = 1 by omega] at g
    exact h.noSwap n self self
  rcases hi.eq_or_lt with eq|lt
  · subst i
    rcases l.two (h.same n) (h.close n).flip
        (T.unequal (by omega : T.t-1 ≤ T.t) (by omega : 0 < T.t-1)).symm r with g|g
    · exact (no g).elim
    exact (h.noBack n e g).elim
  rcases l.two (h.same n) (h.path n (h.line n) lt)
      (T.unequal lt (by omega : i-1 < i+1)) r with g | g
  · exact (no g).elim
  have le := h.earliest n lt (by unfold price; rw [e,g])
  omega

theorem Still.rotate [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q)
    (it : i < T.t) : B.u (T.p i) = T.p (i+1) := by
  induction i with
  | zero => exact h.forward n
  | succ i ih =>
    have e := ih (by omega)
    have pre := h.path n (h.line n) (show i < T.t by omega)
    have j := pre.turn 1
    rw [turn_one,turn_one,e] at j
    rcases pre.flip.two (h.same n) (h.path n (h.line n) it)
      (T.unequal it (by omega : i < i+2)) j with l|l
    · exact (h.noSwap n e l).elim
    exact l

theorem Still.wrap [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) :
    B.u T.h = T.b := by
  obtain ⟨i,hi,e⟩ := h.covers n (B.u T.h)
  cases i with
  | zero => exact e
  | succ i =>
    exact ((T.unequal le_rfl (show i < T.t from hi)).symm
      (B.u.injective (e.trans (h.rotate n hi).symm))).elim

theorem Still.table [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) :
    CernyTable B.u (B.F ∘ B.u) := by
  refine ⟨T.t,T.p,h.covers n,fun _ _ i j ↦ T.inj i j,fun _ ↦ h.rotate n,h.wrap n,?_,?_⟩
  · intro i hi
    exact (congrArg B.F (h.rotate n hi)).trans (T.step hi)
  exact (congrArg B.F (h.wrap n)).trans h.stays

end Dial.Tail

#print axioms Dial.Tail.Still.table

end Cerny206.Wide
