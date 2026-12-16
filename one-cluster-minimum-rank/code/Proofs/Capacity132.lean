/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Fibres132

/-!
# A common capacity and persistence under arbitrary returns
-/

@[expose] public section

noncomputable section

namespace Cerny132

open Finset Cerny104 Cerny105 Cerny106

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {t u v w f : List A} {C I J R S T Y Z : Finset Q}
    {r i j k K q e B n : ℕ}

structure Capacity (δ : A → Q → Q) (C : Finset Q) (r K : ℕ) : Prop where
  hub : Hub δ C r
  exactVotes : ∀ x ∈ C, K * (guests δ C r x).card = (fleet δ C r).card

theorem Hub.capacity (H : Hub δ C r) : ∃ K, Capacity δ C r K := by
  obtain ⟨f,hf⟩ := H.mn.hit
  obtain ⟨z,hz⟩ := H.ne
  have a : run δ f z ∈ out δ f := run_mem (mem_univ z) δ f
  refine ⟨mass δ C f (run δ f z),H,?_⟩
  intro x hx
  rw [H.votes hx,arrivals,card_filter_eq_iff]
  intro I h
  rwa [H.mn.bij (in_fleet.mp h).2 hf]

namespace Capacity

variable (P : Capacity δ C r K)
include P

theorem pos : 0 < K := by
  obtain ⟨x,hx⟩ := P.hub.ne
  have a := card_pos.mpr P.hub.available
  rw [← P.exactVotes x hx] at a
  exact (Nat.mul_pos_iff_of_pos_right (card_pos.mpr (P.hub.visit hx))).mp a

theorem bound (w : List A) (y : Q) : mass δ C w y ≤ K := by
  obtain ⟨x,hx⟩ := P.hub.ne
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr (P.hub.visit hx))
  rw [P.hub.votes hx,P.exactVotes x hx]
  exact card_filter_le .. 

theorem full : mass δ C w y = K ↔ ∀ I ∈ fleet δ C r, y ∈ go δ I w := by
  obtain ⟨x,hx⟩ := P.hub.ne
  have hp := card_pos.mpr (P.hub.visit hx)
  have e : mass δ C w y = K ↔
      mass δ C w y * (guests δ C r x).card = K * (guests δ C r x).card :=
    ⟨fun h ↦ congrArg (· * _) h,Nat.eq_of_mul_eq_mul_right hp⟩
  rw [e,P.hub.votes hx,P.exactVotes x hx,arrivals,card_filter_eq_iff]

theorem preserve (hu : Fits δ C u) (h : mass δ C w y = K) :
    mass δ C (u++w) y = K := by
  apply P.full.mpr
  intro I hI
  rw [go_append]
  exact P.full.mp h _ (sail hI P.hub.mn hu)

theorem minimum (hf : (out δ f).card = r) (hy : y ∈ out δ f) :
    mass δ C f y = K := by
  apply P.full.mpr
  intro I hI
  rwa [P.hub.mn.bij (in_fleet.mp hI).2 hf]

theorem size : C.card = r * K := by
  obtain ⟨f,hf⟩ := P.hub.mn.hit
  have a : ∀ y ∈ go δ C f, mass δ C f y = K := fun _ h ↦ P.minimum hf (go_sub δ C f h)
  have e := mass_total a
  rwa [P.hub.dock hf,hf,eq_comm] at e

theorem cell_size (hf : (out δ f).card = r) (x : Q) :
    (cell δ C f (run δ f x)).card = K :=
  P.minimum hf (run_mem (mem_univ x) _ _)

theorem extend_long (st : go δ C t = C) (s : S ⊆ C)
    (ne : S.Nonempty) (k : S.card < K) :
    ∃ u, S.card < (back δ C (u++t) S).card := by
  obtain ⟨y,hy⟩ := ne
  have a := s hy
  rw [← st] at a
  obtain ⟨x,hx,e⟩ := mem_go.mp a
  obtain ⟨I,hI⟩ := P.hub.visit hx
  obtain ⟨hF,hxI⟩ := in_guests.mp hI
  obtain ⟨_,er,u,rfl⟩ := in_fleet.mp hF
  have least := P.hub.mn.steps (out_min er) t
  rw [← out_append] at least
  have h : y ∈ out δ (u++t) := by
    rw [out_append]
    exact mem_go.mpr ⟨_,hxI,e⟩
  refine ⟨u,k.trans_le ?_⟩
  rw [← P.minimum least.1 h]
  apply card_le_card
  intro z hz
  exact in_back.mpr ⟨cell_sub hz,(in_cell.mp hz).2.symm ▸ hy⟩

end Capacity

end Cerny132
