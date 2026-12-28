/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import TreeGate
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-!
# Integer decoding identity for arbitrary finite families of masks

The hypotheses are the separation of controls, preservation of masks under (3),
and the coordinates obtained by splitting off the constant terms.
-/

@[expose] public section

namespace ThreeRead.TreeGate

def target : Fin 18 → Leaf × Slot :=
  ![(5,0),(5,1),(6,1),(6,2),(7,0),(7,2),(9,1),(9,2),(10,0),
    (10,1),(11,0),(11,2),(13,0),(13,2),(14,1),(14,2),(15,0),(15,1)]

theorem target_missing : ∀ u, missing (target u).1 (target u).2 := by decide

theorem target_inj : ∀ u v, target u = target v → u = v := by decide

structure Masks (I H R : Type*) where
  view : I → H ≃ (Leaf × Slot) × R
  a : I → I → Bool
  b : I → I → Bool
  sep : ∀ i j, (a i j || b i j) = true ↔ i ≠ j
  shift : I → Slot → H → H
  inj : ∀ j t, Function.Injective (shift j t)
  leaf : ∀ i j t h,
    (view i (shift j t h)).1.1 =
      (if a i j then rev t (view i h).1.1 else (view i h).1.1)
  digit3 : ∀ i j t h,
    (view i (shift j t h)).1.2 =
      (if b i j then (view i h).1.2 + t else (view i h).1.2)

namespace Masks

variable {I H R : Type*} (m : Masks I H R)

def col (i : I) (q : H × Slot) : ℤ :=
  entry (m.view i q.1).1.1 (m.view i q.1).1.2 q.2

theorem col_binary (i : I) (q : H × Slot) : m.col i q = 0 ∨ m.col i q = 1 :=
  binary _ _ _

def source (j : I) (p : Fin 18 × R) : H := (m.view j).symm (target p.1, p.2)

def query (j : I) (p : Fin 18 × R) (t : Slot) : H × Slot :=
  (m.shift j t (m.source j p), t)

theorem disjoint {j : I} {p r : Fin 18 × R} {t u : Slot}
    (eq : m.query j p t = m.query j r u) : p = r ∧ t = u := by
  have e : t = u := congrArg Prod.snd eq
  subst u
  have h : m.source j p = m.source j r := m.inj j t (congrArg Prod.fst eq)
  have h' : (target p.1,p.2) = (target r.1,r.2) := (m.view j).symm.injective h
  obtain ⟨ha,hb⟩ := Prod.mk.inj h'
  exact ⟨Prod.ext (target_inj _ _ ha) hb, rfl⟩

theorem column_sum [DecidableEq I] (i j : I) (p : Fin 18 × R) :
    m.col i (m.query j p 0) - m.col i (m.query j p 1) - m.col i (m.query j p 2) =
      if i = j then 1 else 0 := by
  simp only [col, query, m.leaf, m.digit3]
  have h := recover (m.a i j) (m.b i j) (m.view i (m.source j p)).1.1
    (m.view i (m.source j p)).1.2
  by_cases e : i = j
  · subst i
    have z : missing (m.view j (m.source j p)).1.1 (m.view j (m.source j p)).1.2 := by
      simp only [source, Equiv.apply_symm_apply]
      exact target_missing _
    have off : (m.a j j || m.b j j) ≠ true := fun w ↦ ((m.sep j j).mp w) rfl
    rw [ite_eq_left rfl]
    exact (h (Or.inr z)).trans (ite_eq_right off)
  · rw [ite_eq_right e]
    have off := (m.sep i j).mpr e
    exact (h (Or.inl off)).trans (ite_eq_left off)

include m in
theorem count [Fintype H] [Fintype R] (j : I) :
    8 * Fintype.card (Fin 18 × R) = Fintype.card (H × Slot) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_congr (m.view j),
    Fintype.card_prod, Fintype.card_prod]
  simp only [Leaf, Slot, Fintype.card_fin]
  omega

end Masks

end ThreeRead.TreeGate
