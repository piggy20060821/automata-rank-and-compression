/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Omitted149

/-!
# Directly verifiable sufficient conditions on omitted states
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K D T G N : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ} 
    {a : A} {w₀ : List A}

def Peeling (δ : A → Q → Q) (D : ℕ) :=
  ∀ a : A, ∀ U : Finset Q, Disjoint (out δ [a]) U → U.Nonempty →
    ∃ w : List A, w.length ≤ D ∧ (out δ w ∩ U).card = 1

def Nearly (δ : A → Q → Q) :=
  ∀ a : A, Fintype.card Q ≤ (out δ [a]).card + 1

theorem Nearly.peel (h : Nearly δ) (D : ℕ) : Peeling δ D := by
  intro a U s m
  have j := card_le_univ (out δ [a] ∪ U)
  rw [card_union_of_disjoint s] at j
  have b := h a
  have l := card_pos.mpr m
  refine ⟨[],Nat.zero_le _,?_⟩
  rw [out,go_nil,univ_inter]
  omega

theorem Twin.together (h : Twin δ D K a P R) {u : List A} (c : u.length ≤ D)
    (m : (out δ u ∩ (P ∪ R)).Nonempty) :
    1 < (out δ u ∩ (P ∪ R)).card := by
  obtain ⟨x,s⟩ := m
  obtain ⟨t,g⟩ := mem_inter.mp s
  have p : Hit δ u P := by
    rcases mem_union.mp g with j|j
    · exact ⟨x,t,j⟩
    exact (h.tests _ c).mpr ⟨x,t,j⟩
  obtain ⟨y,ty,q⟩ := (h.tests _ c).mp p
  obtain ⟨z,tz,r⟩ := p
  apply Nat.lt_of_not_ge
  intro one
  have e : y = z := card_le_one.mp one y
    (mem_inter.mpr ⟨ty,mem_union_right _ q⟩) z (mem_inter.mpr ⟨tz,mem_union_left _ r⟩)
  exact disjoint_left.mp h.split r (e ▸ q)

theorem Peeling.excludes (h : Peeling δ D) (a : A) (P R : Finset Q) (K : ℕ) :
    ¬Twin δ D K a P R := by
  intro f
  obtain ⟨w,c,j⟩ := h a (P ∪ R) (disjoint_union_right.mpr ⟨f.omitL,f.omitR⟩)
    (f.left.mono subset_union_left)
  exact (not_lt.mpr j.le) (f.together c (card_pos.mp (by omega)))

def Safe (δ : A → Q → Q) (D : ℕ) : Prop :=
  ∀ (a : A) (P R : Finset Q) (K : ℕ), Fintype.card Q ≤ K → ¬Twin δ D K a P R

theorem Peeling.safe (h : Peeling δ D) : Safe δ D :=
  fun a P R K _ ↦ h.excludes a P R K

theorem Safe.of_cliques (f : ∀ a : A, ∀ x ∉ out δ [a], ∀ y ∉ out δ [a],
    MeetBy δ (Fintype.card Q) x y) (D : ℕ) : Safe δ D := by
  intro a P R K c h
  obtain ⟨x,p⟩ := h.left
  obtain ⟨y,q,t⟩ := h.farL x p
  exact t ((f a x (fun m ↦ disjoint_left.mp h.omitL m p)
    y (fun m ↦ disjoint_left.mp h.omitR m q)).extend c)

#print axioms Peeling.safe
#print axioms Safe.of_cliques

end Cerny149
