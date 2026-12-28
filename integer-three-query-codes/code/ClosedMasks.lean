/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import PrefixBits

/-!
# A finite span of masks preserved by every control
-/

@[expose] public section

namespace ThreeRead

open ThreeRead.TreeGate
open scoped Fin.CommRing

abbrev Colour := Leaf × Slot

def plus (c x : Colour) : Colour := (mix c.1 x.1, c.2 + x.2)
def neg (c : Colour) : Colour := (c.1, -c.2)
def run (t : Slot) (a b : Bool) (x : Colour) : Colour :=
  (actLeaf t a x.1, actSlot t b x.2)

theorem plus_comm (c x : Colour) : plus c x = plus x c := by
  exact Prod.ext (mix_comm _ _) (add_comm _ _)

theorem plus_neg (c x : Colour) : plus c (plus (neg c) x) = x :=
  Prod.ext (mix_invol _ _) (add_neg_cancel_left _ _)

theorem neg_plus (c x : Colour) : plus (neg c) (plus c x) = x :=
  Prod.ext (mix_invol _ _) (neg_add_cancel_left _ _)

theorem plus_inj (c : Colour) : Function.Injective (plus c) :=
  Function.LeftInverse.injective (neg_plus c)

theorem run_inj (t : Slot) (a b : Bool) : Function.Injective (run t a b) := by
  intro x y e
  obtain ⟨l,r⟩ := Prod.mk.inj e
  apply Prod.ext
  · cases a
    · exact l
    · exact (Function.LeftInverse.injective
        (show Function.LeftInverse (perm t) (rev t) from fun z ↦ (invs t z).2)) l
  · cases b
    · exact r
    · exact add_right_cancel (show x.2 + t = y.2 + t from r)

variable {I B C : Type*} [Fintype B] [Fintype C]
  {v : B → I → Bit} {w : C → I → Slot}

structure Valid (v : B → I → Bit) (w : C → I → Slot) (f : I → Colour) : Prop where
  zero : Fits v (fun i ↦ x0 (f i).1)
  one : Fits (pair v) (fun i ↦ x1 (f i).1)
  two : Fits (pair (pair v)) (fun i ↦ x2 (f i).1)
  three : Fits (pair (pair (pair v))) (fun i ↦ x3 (f i).1)
  last : Fits w (fun i ↦ (f i).2)

structure Inputs (v : B → I → Bit) (w : C → I → Slot) where
  one : Fits v (fun _ ↦ 1)
  other : Fits w (fun _ ↦ 1)
  a : I → I → Bool
  b : I → I → Bool
  sep : ∀ i j, (a i j || b i j) = true ↔ i ≠ j
  left : ∀ j, Fits v (fun i ↦ bitval (a i j))
  right : ∀ j, Fits w (fun i ↦ tritval (b i j))

variable {f : I → Colour}

theorem Valid.plus (h : Valid v w f) (u : Inputs v w) (c : Colour) :
    Valid v w (fun i ↦ plus c (f i)) := by
  have h1 := u.one.up u.one
  have h2 := h1.up h1
  have h3 := h2.up h2
  exact ⟨((u.one.const (x0 c.1)).add h.zero).map (fun i ↦ (split0 _ _ _ _).symm),
    ((h1.const (x1 c.1)).add h.one).map (fun i ↦ (split1 _ _ _ _).symm),
    ((h2.const (x2 c.1)).add h.two).map (fun i ↦ (split2 _ _ _ _).symm),
    ((h3.const (x3 c.1)).add h.three).map (fun i ↦ (split3 _ _ _ _).symm),
    (u.other.const c.2).add h.last⟩

theorem Valid.run (h : Valid v w f) (u : Inputs v w) (j : I) (t : Slot) :
    Valid v w (fun i ↦ run t (u.a i j) (u.b i j) (f i)) := by
  have hs := u.left j
  have h1 := h.zero.branch u.one
    (fun a i ↦ bitval (u.a i j) * p1 t a) (fun a ↦ hs.scale (p1 t a))
  have h2 := hs.two u.one h.zero h.one (p2 t)
  have h3 := hs.three u.one h.zero h.one h.two (p3 t)
  exact ⟨(h.zero.add (hs.scale (p0 t))).map (fun _ ↦ (step0 _ _ _).symm),
    (h.one.add h1).map (fun _ ↦ (step1 _ _ _).symm),
    (h.two.add h2).map (fun _ ↦ (step2 _ _ _).symm),
    (h.three.add h3).map (fun _ ↦ (step3 _ _ _).symm),
    (h.last.add ((u.right j).scale t)).map (fun _ ↦ (stepSlot _ _ _).symm)⟩

abbrev Rows (v : B → I → Bit) (w : C → I → Slot) := {f : I → Colour // Valid v w f}

abbrev State (v : B → I → Bit) (w : C → I → Slot) := Colour × Rows v w

def view (v : B → I → Bit) (w : C → I → Slot) (i : I) :
    State v w ≃ Colour × Rows v w where
  toFun h := (plus h.1 (h.2.val i), h.2)
  invFun h := (plus (neg (h.2.val i)) h.1, h.2)
  left_inv h := Prod.ext ((congrArg (plus (neg (h.2.val i))) (plus_comm _ _)).trans
    (neg_plus _ _)) rfl
  right_inv _ := Prod.ext ((plus_comm _ _).trans (plus_neg _ _)) rfl

namespace Inputs

variable (u : Inputs v w)

def shift (j : I) (t : Slot) (h : State v w) : State v w :=
  (h.1, ⟨_, (((h.2.property.plus u h.1).run u j t).plus u (neg h.1))⟩)

theorem visible (i j : I) (t : Slot) (h : State v w) :
    (view v w i (u.shift j t h)).1 =
      run t (u.a i j) (u.b i j) (view v w i h).1 := plus_neg _ _

theorem injective (j : I) (t : Slot) : Function.Injective (u.shift j t) := by
  rintro ⟨x,f⟩ ⟨y,g⟩ e
  have xy : x = y := congrArg Prod.fst e
  subst y
  refine Prod.ext rfl (Subtype.ext (funext fun i ↦ ?_))
  have h := congrArg (fun h ↦ (view v w i h).1) e
  change (view v w i (u.shift j t (x,f))).1 = (view v w i (u.shift j t (x,g))).1 at h
  rw [u.visible, u.visible] at h
  exact plus_inj x (run_inj t (u.a i j) (u.b i j) h)

def masks : Masks I (State v w) (Rows v w) where
  view := view v w
  a := u.a
  b := u.b
  sep := u.sep
  shift := u.shift
  inj := u.injective
  leaf i j t h := congrArg Prod.fst (u.visible i j t h)
  digit3 i j t h := congrArg Prod.snd (u.visible i j t h)

end Inputs

end ThreeRead
