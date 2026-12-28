/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Third154

/-!
# Redirecting all cheaply matched neighbours at their first visit

A letter may use several alternative outputs for one deleted state. Different deleted
states must use disjoint slots. The surviving paths from a protected point cannot
meet other paths. The estimate charges every original letter once and does not
multiply the short merger allowance by the number of visits.
-/

@[expose] public section

namespace Cerny155.Redirect

open Finset Cerny104

variable {Q A : Type*} {δ : A → Q → Q} {S D : Finset Q}
    {L T h : ℕ} {x y z w x' y' : Q}

/-- No common input within the allowance identifies the two states. -/
def Apart (δ : A → Q → Q) (h : ℕ) (x y : Q) : Prop :=
  ∀ v : List A, v.length ≤ h → run δ v x ≠ run δ v y

theorem Apart.ne (p : Apart δ h x y) : x ≠ y := p [] (Nat.zero_le _)

theorem Apart.symm (p : Apart δ h x y) : Apart δ h y x :=
  fun v hv ↦ (p v hv).symm

theorem Apart.down (p : Apart δ T x y) (b : h ≤ T) : Apart δ h x y :=
  fun v hv ↦ p v (hv.trans b)

theorem Apart.next (p : Apart δ (h+1) x y) (a : A) : Apart δ h (δ a x) (δ a y) := by
  intro v hv
  exact p (a :: v) (by simpa using hv)

/-- Each protected point is separated from every other point outside the omitted set. -/
structure Shield (δ : A → Q → Q) (S D : Finset Q) (T : ℕ) : Prop where
  outside : ∀ x ∈ S, x ∉ D
  separated : ∀ x ∈ S, ∀ y ∉ D, x ≠ y → Apart δ T x y

/-- An original input with a disjoint system of alternative places.
The preservation proof also covers partial inputs with some empty slots. -/
structure Choice (δ : A → Q → Q) (S D : Finset Q) (L : ℕ) where
  key : A
  slots : Q → Finset Q
  good : ∀ d ∈ D, ∀ s ∈ slots d, s ∈ S ∧
    ∃ v : List A, v.length ≤ L ∧ run δ v d = run δ v s
  distinct : ∀ d ∈ D, ∀ e ∈ D, ∀ s ∈ slots d, s ∈ slots e → d = e

variable [DecidableEq Q]

def Choice.Takes (a : Choice δ S D L) (x y : Q) : Prop :=
  if δ a.key x ∈ D then y ∈ a.slots (δ a.key x) else y = δ a.key x

variable {a : Choice δ S D L}

theorem Choice.Takes.hit (r : a.Takes x y) (b : δ a.key x ∈ D) :
    y ∈ a.slots (δ a.key x) := by
  simpa [Choice.Takes, b] using r

theorem Choice.Takes.miss (r : a.Takes x y) (b : δ a.key x ∉ D) :
    y = δ a.key x := by
  simpa [Choice.Takes, b] using r

theorem Choice.Takes.outside (p : Shield δ S D T) (r : a.Takes x y) : y ∉ D := by
  by_cases b : δ a.key x ∈ D
  · exact p.outside y (a.good _ b _ (r.hit b)).1
  · exact (r.miss b).symm ▸ b

theorem Choice.Takes.split (p : Shield δ S D T)
    (r : a.Takes x x') (s : a.Takes x y') (diff : x' ≠ y') : Apart δ T x' y' := by
  by_cases b : δ a.key x ∈ D
  · exact p.separated _ (a.good _ b _ (r.hit b)).1 _ (s.outside p) diff
  · exact (diff ((r.miss b).trans (s.miss b).symm)).elim

theorem Choice.Takes.restart (p : Shield δ S D T) (r : a.Takes x x') (s : a.Takes y y')
    (e : δ a.key x ∈ D) (d : Apart δ L (δ a.key x) (δ a.key y)) :
    Apart δ T x' y' := by
  obtain ⟨inside,v,b,m⟩ := a.good _ e _ (r.hit e)
  apply p.separated _ inside _ (s.outside p)
  intro eq
  by_cases f : δ a.key y ∈ D
  · exact d.ne (a.distinct _ e _ f _ (r.hit e) (eq.symm ▸ s.hit f))
  · exact d v b (by rw [m, eq, s.miss f])

/-- Crossing an unchanged input costs one, while a visit restores the original separation. -/
theorem Choice.Takes.step (p : Shield δ S D T) (r : a.Takes x x') (s : a.Takes y y')
    (l : L ≤ h) (b : h ≤ T) (d : Apart δ (h+1) x y) : Apart δ h x' y' := by
  have z := d.next a.key
  by_cases e : δ a.key x ∈ D
  · exact (r.restart p s e (z.down l)).down b
  by_cases f : δ a.key y ∈ D
  · exact ((s.restart p r f (z.symm.down l)).down b).symm
  rw [r.miss e, s.miss f]
  exact z

/-- A path records each successive state and the common input schedule. -/
inductive Path : List (Choice δ S D L) → Q → List Q → Q → Prop
  | nil (x : Q) : Path [] x [] x
  | cons {a : Choice δ S D L} {v : List (Choice δ S D L)} {x y z : Q} {u : List Q}
      (r : a.Takes x y) (f : Path v y u z) : Path (a :: v) x (y :: u) z

variable {v : List (Choice δ S D L)} {u u' : List Q}

theorem Path.separation (p : Shield δ S D T)
    (f : Path v x u z) (g : Path v y u' w) (b : L + v.length ≤ T)
    (d : Apart δ (L + v.length) x y) : z ≠ w := by
  induction f generalizing y u' with
  | nil =>
    cases g
    exact d.ne
  | @cons a v x x' z u r f ih =>
    cases g with
    | cons s g =>
      simp only [List.length_cons, ← Nat.add_assoc] at b d
      exact ih g (by omega) (r.step p s (by omega) (by omega) d)

/-- The input length is charged in original letters, even when slots are chosen afresh. -/
theorem Path.distinct (p : Shield δ S D T) (f : Path v x u z) (g : Path v y u' w)
    (b : L + v.length ≤ T) (m : x ∈ S) (o : y ∉ D) (e : x ≠ y) : z ≠ w :=
  f.separation p g b ((p.separated _ m _ o e).down b)

/-- A split cannot be followed by a meeting, even for an unprotected initial point. -/
theorem Path.unique (p : Shield δ S D T) (f : Path v x u z) (g : Path v x u' z)
    (b : L + v.length ≤ T) : u = u' := by
  induction f generalizing u' with
  | nil =>
    cases g
    rfl
  | @cons a v x y z u r f ih =>
    cases g with
    | @cons _ _ _ y' _ _ s g =>
      simp only [List.length_cons] at b
      by_cases d : y = y'
      · subst y'
        exact congrArg (List.cons y) (ih g (by omega))
      exact (f.separation p g (by omega) ((r.split p s d).down (by omega)) rfl).elim

#print axioms Path.distinct
#print axioms Path.unique

end Cerny155.Redirect
