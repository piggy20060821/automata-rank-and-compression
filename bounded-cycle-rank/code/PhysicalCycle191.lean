/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import CycleSets191

/-!
# Recognizing all cycles and finding one through the cardinality iterate
-/

@[expose] public section

noncomputable section

namespace Cerny191.Two

open Function Finset Cerny104 Cerny105 Cerny110
open scoped Classical

open Cerny177.Short

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S : Finset Q} {u v w z a p : List A} {K L b l n : ℕ} {α β h e : ℝ}

variable {x : Q}

omit [Fintype Q] [DecidableEq Q] in
theorem Cycle.included (h : Cycle δ a C) (k : Cycle δ a D) (cx : x ∈ C) (dx : x ∈ D) :
    C ⊆ D := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := h.reach x cx y hy
  exact k.stable i x dx

omit [Fintype Q] [DecidableEq Q] in
theorem Cycle.apart_of_ne (h : Cycle δ a C) (k : Cycle δ a D) (ne : C ≠ D) :
    Disjoint C D :=
  disjoint_left.mpr fun _ hx dx => ne (Subset.antisymm (h.included k hx dx) (k.included h dx hx))

omit [Fintype Q] [DecidableEq Q] in
theorem Cycle.recurrent (h : Cycle δ a C) (hx : x ∈ C) : x ∈ periodicPts (run δ a) := by
  obtain ⟨i,_,ret⟩ := h.reach _ (h.stay x hx) x hx
  apply mk_mem_periodicPts (n:=i+1) (Nat.succ_pos _)
  change (run δ a)^[i+1] x = x
  rwa [rep_run,← iterate_succ_apply] at ret

theorem mem_circuits :
    C ∈ circuits (run δ a) ↔ Cycle δ a C := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact loop_cycle (mem_filter.mp hx).2
  intro h
  obtain ⟨x,hx⟩ := h.live
  have r := h.recurrent hx
  have k := loop_cycle r
  have cx : x ∈ loopSet (run δ a) x := loop_contains r 0
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,r⟩,
    Subset.antisymm (k.included h cx hx) (h.included k hx cx)⟩

theorem falls (δ : A → Q → Q) (a : List A) (x : Q) :
    ∃ C ∈ circuits (run δ a), run δ (rep a (Fintype.card Q)) x ∈ C := by
  rw [rep_run]
  have r := Cerny177.Waves.reaches_periodic (g:=run δ a) (B:=univ)
    (fun y hy => (hy (mem_univ _)).elim) card_univ.le x
  exact ⟨_,mem_circuits.mpr (loop_cycle r),loop_contains r 0⟩

theorem pair_or_single [Nonempty Q] (few : (circuits (run δ a)).card ≤ 2) :
    (∃ C, Single δ a C) ∨ (∃ C D, Pair δ a C D) := by
  obtain ⟨x⟩ := ‹Nonempty Q›
  obtain ⟨U,hU,_⟩ := falls δ a x
  have pos : 0 < (circuits (run δ a)).card := card_pos.mpr ⟨U,hU⟩
  by_cases one : (circuits (run δ a)).card = 1
  · obtain ⟨C,hc⟩ := card_eq_one.mp one
    left
    refine ⟨C,mem_circuits.mp (by rw [hc]; simp),?_⟩
    intro y
    obtain ⟨V,hv,m⟩ := falls δ a y
    rw [hc,mem_singleton] at hv
    rwa [← hv]
  obtain ⟨C,D,ne,eq⟩ := card_eq_two.mp (show (circuits (run δ a)).card = 2 by omega)
  have c : Cycle δ a C := mem_circuits.mp (by rw [eq]; simp)
  have d : Cycle δ a D := mem_circuits.mp (by rw [eq]; simp)
  right
  refine ⟨C,D,c,d,c.apart_of_ne d ne,?_⟩
  intro y
  obtain ⟨V,hv,m⟩ := falls δ a y
  rw [eq,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact mem_union_left _ m
  exact mem_union_right _ m

#print axioms pair_or_single

end Cerny191.Two
