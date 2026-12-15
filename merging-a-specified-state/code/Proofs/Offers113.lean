/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Retire113

/-!
# Charging only the shortest path to any eligible endpoint
-/

@[expose] public section

noncomputable section

namespace Cerny113

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

open Cerny110 Cerny111 Cerny112

/-- Outputs with a distinct partner for the fixed remaining time h. -/
def live (δ : A → Q → Q) (w : List A) (h : ℕ) : Finset Q := by
  classical
  exact (out δ w).filter fun x ↦ ∃ y ∈ out δ w, MeetBy δ h x y ∧ x ≠ y

theorem mem_live : x ∈ live δ w h ↔ x ∈ out δ w ∧
    ∃ y ∈ out δ w, MeetBy δ h x y ∧ x ≠ y := by
  classical
  simp only [live,mem_filter]

theorem live_sub (δ : A → Q → Q) (w : List A) (h : ℕ) : live δ w h ⊆ out δ w :=
  fun _ b ↦ (mem_live.mp b).1

theorem live_small (safe : Alone δ p (w.length+h)) : live δ w h ⊆ free δ p w := by
  intro x hx
  obtain ⟨m,y,my,l,ne⟩ := mem_live.mp hx
  exact (leaves_pair safe m my l ne).1

theorem live_left (δ : A → Q → Q) (u w : List A) (h : ℕ) :
    live δ (u++w) h ⊆ live δ w h := by
  intro x hx
  obtain ⟨m,y,my,l,ne⟩ := mem_live.mp hx
  exact mem_live.mpr ⟨left_sub _ _ _ m,y,left_sub _ _ _ my,l,ne⟩

theorem live_pair (s : (live δ w h).Nonempty) : 2 ≤ (live δ w h).card := by
  obtain ⟨x,m⟩ := s
  obtain ⟨mx,y,my,l,ne⟩ := mem_live.mp m
  exact one_lt_card.mpr ⟨x,m,y,mem_live.mpr ⟨my,x,mx,l.swap,ne.symm⟩,ne⟩

/-- The cost n−|Y| uses every target in Y. The path is taken on the
original machine, aiming at any source producing one of those outputs. -/
theorem many_targets (sc : TransitiveAction δ) (p : Q) (sb : Y ⊆ out δ w) (ne : Y.Nonempty) :
    ∃ u : List A, u.length ≤ Fintype.card Q - Y.card ∧ run δ (u++w) p ∈ Y := by
  let j := Fintype.card Q - Y.card
  let B := ball δ {p} j
  by_contra! bad
  have small : Y ⊆ go δ Bᶜ w := by
    intro x mx
    obtain ⟨y,_,rfl⟩ := mem_go.mp (sb mx)
    apply run_mem
    apply mem_compl.mpr
    intro b
    obtain ⟨v,d,rfl⟩ := ball_point.mp b
    exact bad v d (by rw [run_cat];exact mx)
  have c := (card_le_card small).trans (go_le ..)
  rw [card_compl] at c
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,_,rfl⟩ := mem_go.mp (sb hx)
  obtain ⟨v,e⟩ := sc p y
  have big : ({p} : Finset Q).card + j ≤ B.card := by
    apply ball_growth
    refine ⟨v,fun h ↦ ?_⟩
    have a : y ∈ B := h (mem_go.mpr ⟨_,mem_singleton_self _,e⟩)
    obtain ⟨u,d,rfl⟩ := ball_point.mp a
    exact bad u d (by rw [run_cat];exact hx)
  rw [card_singleton] at big
  have := card_pos.mpr (show Y.Nonempty from ⟨_,hx⟩)
  dsimp only [j] at big
  omega

theorem many_retire (sc : TransitiveAction δ) (ne : (live δ w h).Nonempty)
    (safe : Alone δ p (Fintype.card Q - (live δ w h).card + w.length + h)) :
    ∃ u : List A, u.length ≤ Fintype.card Q - (live δ w h).card ∧
      (live δ (u++w) h).card + 2 ≤ (live δ w h).card := by
  obtain ⟨u,d,m⟩ := many_targets sc p (live_sub ..) ne
  obtain ⟨mx,y,my,l,e⟩ := mem_live.mp m
  have b : Alone δ p ((u++w).length+h) := safe.lower (by rw [List.length_append];omega)
  obtain ⟨i,j,_⟩ := two_absent b rfl l e
  have f : run δ (u++w) p ∉ live δ (u++w) h := fun g ↦ i (live_small b g)
  have g : y ∉ live δ (u++w) h := fun q ↦ j (live_small b q)
  have t : y ∈ live δ w h := mem_live.mpr ⟨my,_,mx,l.swap,e.symm⟩
  have c := card_le_card (show insert (run δ (u++w) p) (insert y (live δ (u++w) h)) ⊆
      live δ w h from insert_subset m (insert_subset t (live_left ..)))
  rw [card_insert_of_notMem (by simp [e,f]),card_insert_of_notMem g] at c
  exact ⟨u,d,c⟩

end Cerny113

