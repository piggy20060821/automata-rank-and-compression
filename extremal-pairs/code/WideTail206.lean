/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideEntry206

/-!
# The actual relative map has a single tail and a highly restricted periodic part
-/

@[expose] public section

namespace Cerny206.Wide

open Function

namespace Dial

variable {Q : Type*} {B : Dial Q}

/-- The tail runs from the unique omission down to the first periodic point.
The point a is the periodic predecessor of that point. -/
structure Tail (B : Dial Q) where
  t : ℕ
  p : ℕ → Q
  a : Q
  pos : 0 < t
  zero : p 0 ∈ periodicPts B.F
  transient : ∀ {i}, 0 < i → i ≤ t → p i ∉ periodicPts B.F
  step : ∀ {i}, i < t → B.F (p (i+1)) = p i
  omitTop : ∀ x, B.F x ≠ p t
  prev : B.F a = p 0
  core : a ∈ periodicPts B.F

theorem tail_exists [Fintype Q] (B : Dial Q) {x y : Q} (ne : x ≠ y) : Nonempty B.Tail := by
  classical
  obtain ⟨u,v,_,s⟩ := B.has_start ne
  obtain ⟨z,w,g,e⟩ := s.collision
  have ns : ¬ Surjective B.F := fun h ↦ g (Finite.injective_iff_surjective.mpr h e)
  rw [Surjective] at ns
  push Not at ns
  obtain ⟨h,omitH⟩ := ns
  have ev := eventually B.F h
  let t := Nat.find ev
  have per : B.F^[t] h ∈ periodicPts B.F := Nat.find_spec ev
  have pos : 0 < t := by
    by_contra! l
    rw [show t = 0 by omega] at per
    obtain ⟨x,_,ex⟩ := (bijOn_periodicPts _).surjOn per
    exact omitH x ex
  let p := fun i : ℕ ↦ B.F^[t-i] h
  obtain ⟨a,ha,ea⟩ := (bijOn_periodicPts _).surjOn per
  refine ⟨⟨t,p,a,pos,per,?_,?_,?_,ea,ha⟩⟩
  · intro i hi _
    exact Nat.find_min ev (show t-i < t by omega)
  · intro i hi
    dsimp only [p]
    rw [show t-i = t-(i+1)+1 by omega,iterate_succ_apply']
  · intro x
    dsimp only [p]
    rw [Nat.sub_self]
    exact omitH x

namespace Tail

variable (T : B.Tail) {x y : Q} {i j : ℕ}

/-- The duplicate output. -/
abbrev b := T.p 0
/-- The incoming transient at the collision. -/
abbrev c := T.p 1
/-- The unique omitted output. -/
abbrev h := T.p T.t

theorem fall (i k : ℕ) (ik : i+k ≤ T.t) : B.F^[k] (T.p (i+k)) = T.p i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, ← Nat.add_assoc, T.step (show i+k < T.t by omega)]
    exact ih (by omega)

theorem fall_sub (ih : i ≤ T.t) (j : ℕ) (ji : j ≤ i) :
    B.F^[j] (T.p i) = T.p (i-j) := by
  simpa only [Nat.sub_add_cancel ji] using T.fall (i-j) j (by omega)

theorem unequal (le : j ≤ T.t) (lt : i < j) : T.p i ≠ T.p j := by
  intro eq
  apply T.transient (show 0 < j by omega) le
  refine mem_periodicPts.mpr ⟨j-i,by omega,?_⟩
  change B.F^[j-i] (T.p j) = T.p j
  rw [T.fall_sub le _ (by omega),show j-(j-i) = i by omega,eq]

theorem inj (il : i ≤ T.t) (jl : j ≤ T.t) (e : T.p i = T.p j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (T.unequal jl lt e).elim
  · exact eq
  · exact (T.unequal il gt e.symm).elim

theorem a_ne (lo : 0 < i) (hi : i ≤ T.t) : T.a ≠ T.p i := by
  intro eq
  have h := T.core
  rw [eq] at h
  exact T.transient lo hi h

theorem ac : T.a ≠ T.c := T.a_ne (by decide) T.pos
theorem bc : T.b ≠ T.c := T.unequal T.pos (by decide)
theorem coll : B.F T.c = T.b := T.step T.pos
theorem pair : B.F T.a = B.F T.c := T.prev.trans T.coll.symm
theorem first : B.Start T.a T.c := B.start_of_collision T.ac T.pair

theorem lift [Finite Q] (lo : 0 < i) (lt : i < T.t) (eq : B.F x = T.p i) :
    x = T.p (i+1) := by
  by_contra ne
  have m := B.same_kernel ne (eq.trans (T.step lt).symm) T.ac T.pair
  have rw := m.map B.F
  rw [eq,T.prev,T.coll] at rw
  exact (T.unequal lt.le lo).symm (rw.left.elim id id)

theorem split [Finite Q] (x : Q) :
    x ∈ periodicPts B.F ∨ ∃ i, 0 < i ∧ i ≤ T.t ∧ x = T.p i := by
  obtain ⟨k,per⟩ := eventually B.F x
  induction k generalizing x with
  | zero => exact .inl per
  | succ k ih =>
    rw [iterate_succ_apply] at per
    rcases ih (B.F x) per with q | ⟨i,lo,hi,eq⟩
    · obtain ⟨y,cy,ey⟩ := (bijOn_periodicPts _).surjOn q
      by_cases e : x = y
      · exact .inl (e.symm ▸ cy)
      rcases (B.same_kernel e ey.symm T.ac T.pair).left with e | e
      · exact .inl (e.symm ▸ T.core)
      · exact .inr ⟨1,by decide,T.pos,e⟩
    · rcases hi.eq_or_lt with rfl | lt
      · exact (T.omitTop x eq).elim
      exact .inr ⟨i+1,by omega,lt,T.lift lo lt eq⟩

theorem periodic_iff [Finite Q] (x : Q) :
    x ∈ periodicPts B.F ↔ ∀ i, 0 < i → i ≤ T.t → x ≠ T.p i := by
  constructor
  · intro px i lo hi e
    exact T.transient lo hi (e ▸ px)
  intro h
  rcases T.split x with p | ⟨i,lo,hi,e⟩
  · exact p
  exact (h i lo hi e).elim

theorem cases_core : (T.a = T.b ∧ ∀ x ∈ periodicPts B.F, B.F x = x) ∨
    (T.a ≠ T.b ∧ B.F T.b = T.a ∧ ∀ x ∈ periodicPts B.F, x = T.a ∨ x = T.b) := by
  by_cases e : T.a = T.b
  · refine .inl ⟨e,fun x px ↦ ?_⟩
    by_cases ex : x = T.a
    · subst x
      exact T.prev.trans e.symm
    rcases (B.peri_pair px T.core ex).left with same | rev
    · exact same.symm
    exact (ex (rev.trans (T.prev.trans e.symm))).elim
  refine .inr ⟨e,?_,?_⟩
  · rcases (B.peri_pair T.core T.zero e).left with same | rev
    · exact (e (same.trans T.prev)).elim
    · exact rev.symm
  intro x px
  by_cases ex : x = T.a
  · exact .inl ex
  rcases B.peri_pair px T.core ex with ⟨_,r⟩|⟨l,_⟩
  · exact (e (r.trans T.prev)).elim
  exact .inr (l.trans T.prev)

end Tail
end Dial

#print axioms Dial.tail_exists
#print axioms Dial.Tail.split
#print axioms Dial.Tail.cases_core

end Cerny206.Wide
