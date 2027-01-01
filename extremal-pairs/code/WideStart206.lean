/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideTurn206
public import Mathlib.Data.Finset.Max

/-!
# One contiguous block per physical permutation orbit
-/

@[expose] public section

namespace Cerny206.Wide

namespace Dial

variable {Q : Type*} {B : Dial Q} {x y z w a b : Q}

theorem equal_at (B : Dial Q) (h : Match x y a b) : B.d x y = B.d a b := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact B.flip _ _

theorem pair_pos (B : Dial Q) : 0 < B.d x y ↔ x ≠ y := by
  constructor
  · rintro h rfl
    rw [B.zero] at h
    omega
  · exact fun h ↦ B.pos h

theorem forward (B : Dial Q) (x y : Q) : B.d x y ≤ B.d (B.u x) (B.u y) + 1 := by
  by_cases ne : x = y
  · subst y
    rw [B.zero]
    omega
  exact (B.step ne).trans_le (Nat.add_le_add_right (min_le_left _ _) _)

theorem prev (B : Dial Q) (ne : x ≠ y) :
    B.d (B.u.symm x) (B.u.symm y) = min (B.d x y) (B.d (B.F x) (B.F y)) + 1 := by
  rw [B.step (B.u.symm.injective.ne ne), B.u.apply_symm_apply, B.u.apply_symm_apply]

/-- The highest price in a permutation orbit. -/
def Start (B : Dial Q) (x y : Q) : Prop := B.d (B.F x) (B.F y) < B.d x y

theorem Start.ne (h : B.Start x y) : x ≠ y := B.pair_pos.mp (Nat.zero_lt_of_lt h)

theorem Start.flip (h : B.Start x y) : B.Start y x := by
  unfold Start at *
  rwa [B.flip (B.F y), B.flip y]

theorem Start.replace (h : B.Start x y) (g : Match x y a b) : B.Start a b := by
  unfold Start at *
  rwa [← B.equal_at (g.map B.F), ← B.equal_at g]

theorem Start.before (h : B.Start x y) :
    B.d (B.u.symm x) (B.u.symm y) = B.d (B.F x) (B.F y) + 1 := by
  rw [B.prev h.ne, min_eq_right (Nat.le_of_lt h)]

theorem Start.next (h : B.Start x y) (ne : B.F x ≠ B.F y) : B.Start (B.F x) (B.F y) := by
  by_contra hn
  have hl := Nat.le_of_not_lt hn
  have e := B.prev ne
  rw [min_eq_left hl, ← h.before] at e
  have m := (B.sep (B.u.symm.injective.ne ne) e).map B.u
  simp only [Equiv.apply_symm_apply] at m
  exact (Nat.ne_of_lt h) (B.equal_at m)

theorem Start.rewind (h : B.Start x y) (k : ℕ) {z w : Q}
    (lo : B.d (B.turn k z) (B.turn k w) ≤ B.d x y) : B.d z w ≤ B.d x y := by
  induction k generalizing z w with
  | zero => exact lo
  | succ k ih =>
    have le := ih (z := B.u z) (w := B.u w) lo
    rcases le.eq_or_lt with eq | lt
    · have ne := B.pair_pos.mp (eq.symm ▸ B.pos h.ne : 0 < B.d (B.u z) (B.u w))
      have e := B.equal_at ((B.sep ne eq).map B.u.symm)
      rw [B.u.symm_apply_apply, B.u.symm_apply_apply, h.before] at e
      exact e.trans_le h
    exact (B.forward _ _).trans lt

theorem Start.upper [Finite Q] (h : B.Start x y) (g : B.Ring x y a b) :
    B.d a b ≤ B.d x y := by
  obtain ⟨k, m⟩ := g.symm
  exact h.rewind k (B.equal_at m).le

theorem Start.unique [Finite Q] (h : B.Start x y) (g : B.Start a b)
    (r : B.Ring x y a b) : Match x y a b :=
  B.sep h.ne (le_antisymm (g.upper r.symm) (h.upper r))

theorem hit (B : Dial Q) (k i : ℕ) (hi : i ≤ B.d x y)
    (lo : B.d (B.turn k x) (B.turn k y) ≤ i) :
    ∃ j, B.d (B.turn j x) (B.turn j y) = i := by
  induction k generalizing x y with
  | zero => exact ⟨0, le_antisymm lo hi⟩
  | succ k ih =>
    rcases hi.eq_or_lt with eq|lt
    · exact ⟨0, eq.symm⟩
    obtain ⟨j, e⟩ := ih (x := B.u x) (y := B.u y)
      (Nat.le_of_succ_le_succ (Nat.le_trans lt (B.forward x y))) lo
    exact ⟨j+1,e⟩

theorem Start.fill [Finite Q] (h : B.Start x y) (lo : B.d (B.F x) (B.F y) < B.d a b)
    (hi : B.d a b ≤ B.d x y) : B.Ring x y a b := by
  obtain ⟨k, l, r⟩ := B.rewind 1 (B.u.symm x) (B.u.symm y)
  simp only [turn_one, Equiv.apply_symm_apply] at l r
  obtain ⟨j,e⟩ := B.hit k _ hi (by rw [l,r,h.before]; exact lo)
  have ne := B.pair_pos.mp (Nat.zero_lt_of_lt (lo.trans_eq e.symm))
  exact ⟨j,B.sep ne e⟩

theorem Start.previous [Finite Q] (h : B.Start x y) (g : B.Start a b)
    (lt : B.d a b < B.d x y) : B.d a b ≤ B.d (B.F x) (B.F y) := by
  by_contra! bad
  exact (Nat.ne_of_lt lt) (B.equal_at (h.unique g (h.fill bad lt.le))).symm

theorem Start.lower [Finite Q] (h : B.Start x y) (r : B.Ring x y a b) :
    B.d (B.F x) (B.F y) < B.d a b := by
  by_contra! bad
  have ne := B.pair_pos.mp ((B.pos (r.ne h.ne)).trans_le bad)
  obtain ⟨k,m⟩ := r
  have le := (h.next ne).rewind k ((B.equal_at m).le.trans bad)
  exact (Nat.not_le_of_gt h) le

theorem Start.block [Finite Q] (h : B.Start x y) :
    B.Ring x y a b ↔ B.d (B.F x) (B.F y) < B.d a b ∧ B.d a b ≤ B.d x y :=
  ⟨fun r ↦ ⟨h.lower r, h.upper r⟩, fun g ↦ h.fill g.1 g.2⟩

theorem has_start [Fintype Q] (B : Dial Q) (ne : x ≠ y) :
    ∃ a b, B.Ring x y a b ∧ B.Start a b := by
  classical
  let M := Finset.univ.filter fun p : Q × Q ↦ B.Ring x y p.1 p.2
  have ok : M.Nonempty := ⟨(x,y),Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,B.ring_refl x y⟩⟩
  obtain ⟨⟨a,b⟩,m,max⟩ := M.exists_max_image (fun p ↦ B.d p.1 p.2) ok
  have r : B.Ring x y a b := (Finset.mem_filter.mp m).2
  refine ⟨a,b,r,?_⟩
  have back : B.Ring a b (B.u.symm a) (B.u.symm b) :=
    Ring.symm ⟨1,.inl ⟨B.u.apply_symm_apply _,B.u.apply_symm_apply _⟩⟩
  have le : B.d (B.u.symm a) (B.u.symm b) ≤ B.d a b :=
    max (B.u.symm a, B.u.symm b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.trans back⟩)
  rw [B.prev (r.ne ne)] at le
  unfold Start
  omega

end Dial

#print axioms Dial.Start.block
#print axioms Dial.has_start

end Cerny206.Wide
