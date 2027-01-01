/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideDial206
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The actual orbit relation on points and pairs
-/

@[expose] public section

namespace Cerny206.Wide

open Function

variable {Q : Type*}

/-- The simultaneous return of two points. -/
theorem return_two [Finite Q] (g : Q → Q) (inj : Injective g) (x y : Q) :
    ∃ k : ℕ, g^[k] (g x) = x ∧ g^[k] (g y) = y := by
  have pair : Injective (Prod.map g g) := fun a b e ↦
    Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e))
  obtain ⟨m, hm, ret⟩ := mem_periodicPts.mp (pair.mem_periodicPts (x,y))
  cases m with
  | zero => omega
  | succ k =>
    change (Prod.map g g)^[k+1] (x,y) = (x,y) at ret
    rw [Prod.map_iterate] at ret
    exact ⟨k, congrArg Prod.fst ret, congrArg Prod.snd ret⟩

namespace Dial

variable (B : Dial Q) {x y z a b c e : Q} {k : ℕ}

/-- The actual point reached by k uses of the permutation letter. -/
def turn (k : ℕ) (x : Q) := B.u^[k] x

@[simp] theorem turn_zero (x : Q) : B.turn 0 x = x := rfl
@[simp] theorem turn_one (x : Q) : B.turn 1 x = B.u x := rfl

theorem turn_add (i j : ℕ) (x : Q) :
    B.turn (i+j) x = B.turn i (B.turn j x) := iterate_add_apply B.u i j x

theorem turn_comm (i j : ℕ) (x : Q) :
    B.turn i (B.turn j x) = B.turn j (B.turn i x) := by
  rw [← B.turn_add, Nat.add_comm, B.turn_add]

theorem turn_inj (k : ℕ) : Injective (B.turn k) := B.u.injective.iterate k

theorem rewind [Finite Q] (k : ℕ) (x y : Q) :
    ∃ j, B.turn j (B.turn k x) = x ∧ B.turn j (B.turn k y) = y := by
  obtain ⟨j, l, r⟩ := return_two (B.turn k) (B.turn_inj k) x y
  have mul (v : Q) : (B.turn k)^[j] v = B.turn (k*j) v := by
    exact congrFun (iterate_mul B.u k j).symm _
  rw [mul] at l r
  exact ⟨_,l,r⟩

/-- Membership in the same point cycle. -/
def Along (x a : Q) : Prop := ∃ i, B.turn i x = a

/-- Membership in the same unordered pair orbit. -/
def Ring (x y a b : Q) : Prop := ∃ i, Match (B.turn i x) (B.turn i y) a b

theorem along_refl (x : Q) : B.Along x x := ⟨0,rfl⟩
theorem ring_refl (x y : Q) : B.Ring x y x y := ⟨0,.inl ⟨rfl,rfl⟩⟩

variable {B}

theorem Along.trans (h : B.Along x y) (g : B.Along y z) : B.Along x z := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨j+i, B.turn_add j i x⟩

theorem Along.symm [Finite Q] (h : B.Along x y) : B.Along y x := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,l,_⟩ := B.rewind i x x
  exact ⟨j,l⟩

theorem Ring.flip (h : B.Ring x y a b) : B.Ring x y b a := by
  obtain ⟨i,m⟩ := h
  exact ⟨i,m.flip⟩

theorem Ring.switch (h : B.Ring x y a b) : B.Ring y x a b := by
  obtain ⟨i,m⟩ := h
  exact ⟨i,m.symmLeft⟩

theorem Ring.symm [Finite Q] (h : B.Ring x y a b) : B.Ring a b x y := by
  obtain ⟨i,m⟩ := h
  obtain ⟨j,l,r⟩ := B.rewind i x y
  have w := m.back.map (B.turn j)
  rw [l,r] at w
  exact ⟨j,w⟩

theorem Ring.trans (h : B.Ring x y a b) (g : B.Ring a b c e) : B.Ring x y c e := by
  obtain ⟨i,m⟩ := h
  obtain ⟨j,n⟩ := g
  refine ⟨j+i, ?_⟩
  rw [B.turn_add, B.turn_add]
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact n
  · exact n.symmLeft

theorem Ring.turn (h : B.Ring x y a b) (k : ℕ) :
    B.Ring x y (B.turn k a) (B.turn k b) :=
  h.trans ⟨k, .inl ⟨rfl,rfl⟩⟩

theorem Ring.sides (h : B.Ring x y a b) :
    (B.Along x a ∧ B.Along y b) ∨ (B.Along x b ∧ B.Along y a) := by
  obtain ⟨i,⟨l,r⟩ | ⟨l,r⟩⟩ := h
  · exact .inl ⟨⟨i,l⟩,⟨i,r⟩⟩
  · exact .inr ⟨⟨i,l⟩,⟨i,r⟩⟩

theorem Ring.ne (h : B.Ring x y a b) (g : x ≠ y) : a ≠ b := by
  obtain ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · exact (B.turn_inj i).ne g
  · exact (B.turn_inj i).ne g.symm

theorem Ring.fixed (h : B.Ring x y a b) {p : Q} (fixed : B.u p = p) (g : x = p) :
    a = p ∨ b = p := by
  obtain ⟨i,m⟩ := h
  subst x
  have eq : B.turn i p = p := iterate_fixed fixed i
  rw [eq] at m
  exact m.left.imp Eq.symm Eq.symm

end Dial

#print axioms Dial.Ring.symm

end Cerny206.Wide
