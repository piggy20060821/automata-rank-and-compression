/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Game152
public import Sheets152

/-!
# Combining partial assignments that share only fixed coordinates
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

universe uQ
variable {Q : Type uQ} {G : ℕ → Finset Q → Prop} {H : Finset Q → Prop}
    {X Y Z R C D : Finset Q} {x : Q} {n m : ℕ}

def Fits (H : Finset Q → Prop) (R Z : Finset Q) : Prop :=
  Z ⊆ R ∧ ∀ x ∈ R, Fixed H R x → x ∈ Z

theorem Fits.self (H : Finset Q → Prop) (R : Finset Q) : Fits H R R :=
  ⟨Subset.rfl,fun _ p _ ↦ p⟩

theorem Fits.up (a : Fits H Y Z) (s : Y ⊆ R) (h : Hits H Y) : Fits H R Z := by
  refine ⟨a.1.trans s,fun x m f ↦ a.2 x ((f s h).mpr m) (f.down s h)⟩

theorem Fits.eq (a : Fits H R Y) (b : Fits H R Z) (f : Fixed H R x) :
    x ∈ Y ↔ x ∈ Z := ⟨fun m ↦ b.2 x (a.1 m) f,fun m ↦ a.2 x (b.1 m) f⟩

variable [DecidableEq Q]

def UnitTest (H : Finset Q → Prop) (R C : Finset Q) : Prop :=
  ∀ ⦃Z⦄, Fits H R Z → ∑ x ∈ Z, ones C x = 1

theorem UnitTest.down (a : UnitTest H R C) (s : Y ⊆ R) (h : Hits H Y) :
    UnitTest H Y C := fun _ b ↦ a (b.up s h)

theorem Game.single (g : Game H G) (h : G (n+1) R) (c : H C) :
    ∃ Y, G n Y ∧ Y ⊆ R ∧ UnitTest H Y C := by
  obtain ⟨x,m,l⟩ := g.hits h c
  obtain ⟨Y,j,s,u,d⟩ := g.select h m
  have f : Fixed H Y x := by
    intro Z t e
    obtain ⟨y,v,b⟩ := e c
    exact iff_of_true ((d c l y (t v) b) ▸ v) u
  refine ⟨Y,j,s,?_⟩
  intro Z a
  rw [sum_eq_single_of_mem x (a.2 _ u f)]
  · simp [ones,l]
  intro y v ne
  have b : y ∉ C := fun k ↦ ne (d c l y (a.1 v) k)
  simp [ones,b]

theorem Game.complete (g : Game H G) {J : Finset (Finset Q)}
    (h : G (n+J.card) R) (ok : ∀ C ∈ J, H C) :
    ∃ Y, G n Y ∧ Y ⊆ R ∧ ∀ C ∈ J, UnitTest H Y C := by
  induction J using Finset.induction_on generalizing R with
  | empty => exact ⟨R,by simpa using h,Subset.rfl,by simp⟩
  | @insert C J a ih =>
    rw [card_insert_of_notMem a,← Nat.add_assoc] at h
    obtain ⟨Z,b,s,f⟩ := g.single h (ok C (mem_insert_self ..))
    obtain ⟨Y,c,t,k⟩ := ih b (fun _ j ↦ ok _ (mem_insert_of_mem j))
    refine ⟨Y,c,t.trans s,?_⟩
    intro D l
    rcases mem_insert.mp l with rfl|p
    · exact f.down t (g.hits c)
    exact k D p

omit [DecidableEq Q] in
theorem same_sum {f : Q → ℝ} (a : Fits H R Y) (b : Fits H R Z)
    (e : ∀ x ∈ R, f x ≠ 0 → (x ∈ Y ↔ x ∈ Z)) :
    ∑ x ∈ Y, f x = ∑ x ∈ Z, f x := by
  classical
  calc
    _ = ∑ x ∈ Y ∩ Z, f x := by
      symm
      apply sum_subset inter_subset_left
      intro x h l
      by_contra c
      exact l (mem_inter.mpr ⟨h,(e x (a.1 h) c).mp h⟩)
    _ = _ := by
      apply sum_subset inter_subset_right
      intro x h l
      by_contra c
      exact l (mem_inter.mpr ⟨(e x (b.1 h) c).mpr h,h⟩)

#print axioms Game.complete

end Cerny152
