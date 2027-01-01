/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideStart206

/-!
# One external pair per final interval and the periodic alternative
-/

@[expose] public section

namespace Cerny206.Wide

open Function

namespace Dial

variable {Q : Type*} {B : Dial Q} {x y z w a b : Q}

theorem Start.merge {x y : Q} (h : B.Start x y) : ∃ k, B.F^[k] x = B.F^[k] y := by
  by_cases ne : B.F x = B.F y
  · exact ⟨1,ne⟩
  obtain ⟨k, e⟩ := (h.next ne).merge
  exact ⟨k+1, e⟩
termination_by B.d x y
decreasing_by exact h

theorem Start.collision {x y : Q} (h : B.Start x y) : ∃ a b, a ≠ b ∧ B.F a = B.F b := by
  by_cases ne : B.F x = B.F y
  · exact ⟨x,y,h.ne,ne⟩
  exact (h.next ne).collision
termination_by B.d x y
decreasing_by exact h

theorem start_of_collision (B : Dial Q) (ne : x ≠ y) (e : B.F x = B.F y) : B.Start x y := by
  unfold Start
  rw [e, B.zero]
  exact B.pos ne

theorem Start.follow [Finite Q] {x y : Q} (h : B.Start x y) (g : B.Start a b)
    (le : B.d a b ≤ B.d x y) : ∃ k, Match (B.F^[k] x) (B.F^[k] y) a b := by
  rcases le.eq_or_lt with eq|lt
  · exact ⟨0, B.sep h.ne eq.symm⟩
  have lo := h.previous g lt
  have ne := B.pair_pos.mp ((B.pos g.ne).trans_le lo)
  obtain ⟨k,m⟩ := (h.next ne).follow g lo
  exact ⟨k+1,m⟩
termination_by B.d x y
decreasing_by exact h

theorem Start.inject [Finite Q] (h : B.Start x y) (g : B.Start a b)
    (e : B.d (B.F x) (B.F y) = B.d (B.F a) (B.F b)) : Match x y a b := by
  have w := B.sep (B.u.symm.injective.ne h.ne)
    (h.before.trans ((congrArg (· + 1) e).trans g.before.symm))
  have m := w.map B.u
  simp only [Equiv.apply_symm_apply] at m
  exact m

theorem same_kernel [Finite Q] (B : Dial Q) (h : x ≠ y) (eq : B.F x = B.F y)
    (g : a ≠ b) (e : B.F a = B.F b) : Match x y a b := by
  apply (B.start_of_collision h eq).inject (B.start_of_collision g e)
  rw [eq,e,B.zero,B.zero]

/-- A cut through whole blocks has just one possible external preimage. -/
theorem Start.entry [Finite Q] (h : B.Start a b) (cut : B.d (B.F x) (B.F y) ≤ B.d a b)
    (out : B.d a b < B.d x y) : B.Start x y ∧ Match (B.F x) (B.F y) a b := by
  have g : B.Start x y := cut.trans_lt out
  have eq := le_antisymm cut (g.previous h out)
  exact ⟨g,(B.sep h.ne eq.symm).back⟩

theorem Start.only [Finite Q] (h : B.Start a b) (g : B.Start z w)
    (link : Match (B.F z) (B.F w) a b) (cut : B.d (B.F x) (B.F y) ≤ B.d a b)
    (out : B.d a b < B.d x y) : Match x y z w := by
  obtain ⟨hx,m⟩ := h.entry cut out
  exact hx.inject g ((B.equal_at m).trans (B.equal_at link).symm)

theorem Start.last [Finite Q] (h : B.Start a b) (e : B.F a = B.F b) (ne : x ≠ y) :
    B.Ring a b x y ↔ B.d x y ≤ B.d a b := by
  rw [h.block,e,B.zero]
  exact and_iff_right (B.pos ne)

theorem Start.lastTwo [Finite Q] (h : B.Start a b) (e : B.F a = B.F b)
    (g : B.Start z w) (link : Match (B.F z) (B.F w) a b) (ne : x ≠ y) :
    B.Ring a b x y ∨ B.Ring z w x y ↔ B.d x y ≤ B.d z w := by
  have l := B.equal_at link
  have u : B.d (B.F z) (B.F w) < B.d z w := g
  rw [h.last e ne,g.block]
  omega

variable {f : Q → Q}

theorem eventually [Finite Q] (f : Q → Q) (x : Q) : ∃ k, f^[k] x ∈ periodicPts f := by
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ ↦ f^[m] x)
  have aux (r s : ℕ) (lt : r < s) (eq : f^[r] x = f^[s] x) : f^[r] x ∈ periodicPts f := by
    refine mem_periodicPts.mpr ⟨s-r,by omega,?_⟩
    change f^[s-r] (f^[r] x) = f^[r] x
    rw [← iterate_add_apply,Nat.sub_add_cancel lt.le,eq]
  rcases ne.lt_or_gt with lt | lt
  · exact ⟨i,aux _ _ lt e⟩
  · exact ⟨j,aux _ _ lt e.symm⟩

theorem peri_image (h : x ∈ periodicPts f) (k : ℕ) : f^[k] x ∈ periodicPts f := by
  obtain ⟨m,hm,p⟩ := mem_periodicPts.mp h
  exact mem_periodicPts.mpr ⟨m,hm,p.apply_iterate k⟩

theorem peri_no_start (B : Dial Q) (px : x ∈ periodicPts B.F) (py : y ∈ periodicPts B.F) :
    B.d x y ≤ B.d (B.F x) (B.F y) := by
  by_contra! h
  have s : B.Start x y := h
  obtain ⟨k,e⟩ := s.merge
  apply s.ne
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply'] at e
    exact ih ((bijOn_periodicPts _).injOn (peri_image px k) (peri_image py k) e)

theorem peri_mono (B : Dial Q) (px : x ∈ periodicPts B.F) (py : y ∈ periodicPts B.F)
    (k : ℕ) : B.d x y ≤ B.d (B.F^[k] x) (B.F^[k] y) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact ih.trans (B.peri_no_start (peri_image px k) (peri_image py k))

theorem peri_pair (B : Dial Q) (px : x ∈ periodicPts B.F) (py : y ∈ periodicPts B.F)
    (ne : x ≠ y) : Match x y (B.F x) (B.F y) := by
  apply B.sep ne
  refine le_antisymm (B.peri_no_start px py) ?_
  obtain ⟨i,hi,u⟩ := mem_periodicPts.mp px
  obtain ⟨j,hj,v⟩ := mem_periodicPts.mp py
  have l : B.F^[i*j] x = x := u.mul_const j
  have r : B.F^[i*j] y = y := by rw [Nat.mul_comm]; exact v.mul_const i
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hi hj).ne'
  rw [e,iterate_succ_apply] at l r
  have m := B.peri_mono (peri_image px 1) (peri_image py 1) k
  change B.d (B.F x) (B.F y) ≤ B.d (B.F^[k] (B.F x)) (B.F^[k] (B.F y)) at m
  rwa [l,r] at m

end Dial

#print axioms Dial.Start.entry
#print axioms Dial.Start.follow
#print axioms Dial.peri_pair

end Cerny206.Wide
