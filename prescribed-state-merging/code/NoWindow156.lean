/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Threshold156
public import RedirectMatching156

/-!
# Uniform subquadratic obstruction to a persistent strict Hall interval
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Redirect

open Finset Cerny104 Cerny155.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V X Y : Finset Q} {L h a n K b j q d r g : ℕ} {u v : List A}

def windowCap (a : ℕ) :=
  max (density a) (Cerny156.Crossing.cutoff (density a))

/-- A positive quadratic time interval cannot satisfy the fixed
strict expansion conditions, even for a single protected state. -/
theorem no_window (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ u : List A, ∀ x y, run δ u x = run δ u y)
    (size : 2 ≤ Fintype.card Q) (pos : S.Nonempty) (scale : 0 < a)
    (big : windowCap a ≤ Fintype.card Q) (enough : Fintype.card Q^2/a ≤ h)
    (w : Window δ S L h) : False := by
  obtain ⟨dn,cut⟩ := max_le_iff.mp big
  obtain ⟨K,b,j,q,r,g,f⟩ := setting scale dn enough
  have time := f.fit
  obtain ⟨V,t,v,len,localdeg⟩ := root w (U:=L+10*b) f.positive f.root
    (by omega) (by omega)
  obtain ⟨l,z,X,u,aX,free,bu,limit,gap,_,loss⟩ :=
    crossing w t sc reset size pos len (U:=L+10*b) le_rfl
      (by omega) f.space f.count f.fuel
  refine Cerny156.Crossing.no_many f.scale f.positive cut f.many free
    ?_ limit loss f.pack gap ((Nat.mul_le_mul_right q (by omega)).trans f.bill)
  intro x hx
  obtain ⟨B,e,p⟩ := localdeg x (aX hx)
  exact ⟨B,e,fun y hy ↦ p y (aX hy)⟩

def halfCap (s : ℕ) := max (7*s) (windowCap (4*(7*s)^4))

theorem forbidden (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ u : List A, ∀ x y, run δ u x = run δ u y)
    (scale : 0 < a) (big : halfCap a ≤ Fintype.card Q) :
    ¬∃ L S, Fintype.card Q / 2 ≤ (7*a-1)*S.card ∧
      Window δ S L (depth (Fintype.card Q) a) := by
  obtain ⟨n,c⟩ := max_le_iff.mp big
  rintro ⟨L,S,m,w⟩
  have e : S.Nonempty := by
    by_contra t
    rw [not_nonempty_iff_eq_empty.mp t,card_empty,Nat.mul_zero] at m
    omega
  exact no_window sc reset (by omega) e (by positivity) c le_rfl w

/-- The word is found for every specified set of size at least n/2. -/
theorem half_fast (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ u : List A, ∀ x y, run δ u x = run δ u y)
    (scale : 0 < a) (big : halfCap a ≤ Fintype.card Q)
    (large : Fintype.card Q ≤ 2*X.card) :
    ∃ v : List A, v.length ≤ Fintype.card Q^2/a ∧
      ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ run δ v x = run δ v y :=
  half_price sc reset scale (max_le_iff.mp big).1 (forbidden sc reset scale big) large

theorem overload (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ u : List A, ∀ x y, run δ u x = run δ u y)
    (scale : 0 < a) (big : halfCap a ≤ Fintype.card Q)
    {m : Q → ℕ} (large : Fintype.card Q ≤ total m) :
    ∃ v : List A, v.length ≤ Fintype.card Q^2/a ∧ ∃ y, 3 ≤ send δ v m y := by
  by_contra! no
  have s : Safe δ (Fintype.card Q^2/a) m := fun v h y ↦ Nat.le_of_lt_succ (no v h y)
  exact forbidden sc reset scale big (long_window sc reset scale (max_le_iff.mp big).1 s large)

#print axioms no_window
#print axioms half_fast
#print axioms overload

end Redirect

end Cerny156
