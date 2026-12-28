/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import RouteMachine

/-!
# A common uniform test for every starting position
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

variable {V : Type*} [DecidableEq V] {d L B : ℕ}
  [NeZero L] [NeZero B] (m : Selector V d) (A : Finset V) (o : V)

def trial (L : ℕ) (u : V) : List Bool :=
  false :: true :: (m.seed u ++ (true :: List.replicate L false))

omit [DecidableEq V] [NeZero L] in
theorem trial_length (u : V) : (trial m L u).length = L+d+3 := by
  simp [trial,m.size]
  omega

/-- A helper is assigned a dummy position. Its success is unconditional. -/
def origin : Space V L B → V
  | .inl (x,_) => x
  | .inr _ => o

def address (L : ℕ) (x u : V) : V :=
  run m.move (List.replicate L false)
    (m.move true (run m.move (m.seed u) (m.move true (m.move false x))))

omit [DecidableEq V] [NeZero L] in
theorem uniform_row (x : V) : Function.Bijective (address m L x) :=
  (running_perm m _).comp ((m.perm true).comp (m.row _))

theorem already (db : d+2 < B) (u : V) :
    run (machine (L:=L) (B:=B) m A o)
      (true :: (m.seed u ++ (true :: List.replicate L false))) (help 0) = help 0 := by
  let w := true :: (m.seed u ++ [true])
  have shape : true :: (m.seed u ++ (true :: List.replicate L false)) =
      w ++ List.replicate L false := by simp [w]
  obtain ⟨j,hj⟩ := kept (L:=L) m A o w (0:Fin B) (by simp [w,m.size]; omega)
  rw [shape,run_cat,Function.comp_apply,hj,help_zero]

theorem hit_test (dl : d < L) (db : d+2 < B) (s : Space V L B) (u : V)
    (hit : address m L (origin o s) u ∈ A) : run (machine m A o) (trial m L u) s = help 0 := by
  rcases s with ⟨x,i⟩ | j
  · change run (machine (L:=L) (B:=B) m A o) (trial m L u) (main x i) = _
    rw [trial,run_cons,main_step]
    split
    · exact already m A o db u
    obtain ⟨k,hk⟩ := no_test (B:=B) m A o (m.seed u)
      (m.move true (m.move false x)) (0:Fin L) (by simp [m.size,dl])
    rw [run_cons,restart,run_cat,Function.comp_apply,hk,run_cons,restart,tested]
    exact ite_eq_left hit
  exact already m A o db u

theorem simultaneous (dl : d < L) (db : d+2 < B) (S : Finset (Space V L B))
    (pos : S.Nonempty) (u : V)
    (hit : ∀ x ∈ S.image (origin o), address m L x u ∈ A) :
    (go (machine m A o) S (trial m L u)).card = 1 := by
  have e (s) (hs : s ∈ S) : run (machine m A o) (trial m L u) s = help 0 :=
    hit_test m A o dl db s u (hit _ (mem_image_of_mem _ hs))
  apply card_eq_one.mpr
  refine ⟨help 0,?_⟩
  ext y
  rw [mem_singleton]
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_go.mp h
    exact e x hx
  rintro rfl
  obtain ⟨x,hx⟩ := pos
  exact mem_go.mpr ⟨x,hx,e _ hx⟩

#print axioms simultaneous

end Binary
end Cerny195
