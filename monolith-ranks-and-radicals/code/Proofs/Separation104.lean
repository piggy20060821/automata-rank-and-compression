/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Images104

/-!
# Separation of two image indicators by a physical word
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset Augmentation

namespace Design

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K]
  {δ : A → Q → Q} {r k : ℕ} {E F : Finset Q} {w : List A} {f : Q → Q}

def vector (K : Type*) [Field K] (E : Finset Q) (o : Q) : V Q K :=
  ∑ x ∈ E, diff K x o

theorem vector_ne (K : Type*) [Field K] (o : Q) (h : E.card = F.card) (n : E ≠ F) :
    vector K E o ≠ vector K F o := by
  have a : ¬ E ⊆ F := fun i ↦ n (eq_of_subset_of_card_le i h.ge)
  obtain ⟨x,hx,fx⟩ := not_subset.mp a
  intro eq
  have p := congrArg (fun v : V Q K ↦ v.val x) eq
  simp only [vector,Submodule.coe_sum,sum_apply,diff_apply,sum_sub_distrib,sum_const,h] at p
  simp [hx,fx] at p

theorem live_vector (K : Type*) [Field K] (o : Q) (m : Former δ r) (h : rk δ w = r)
    (a : E ∈ live (images δ r) (run δ w)) :
    action K (run δ w) (vector K E o) = vector K (colours (run δ w)) (run δ w o) := by
  obtain ⟨u,v⟩ := mem_live.mp a
  have b := (m.test h).test _ u v
  have inj : Set.InjOn (run δ w) ↑E :=
    card_image_iff.mp (by rw [b,(m.test h).rank,uniform u])
  rw [vector,map_sum,vector,← b,sum_image inj]
  exact sum_congr rfl (fun i _ ↦ action_diff _ _ _)

theorem mono_vector (K : Type*) [Field K] (o : Q)
    {y : Q} (p : E ⊆ cell f y) :
    action K f (vector K E o) = E.card • diff K y (f o) := by
  rw [vector,map_sum]
  have e (i) (hi : i ∈ E) : action K f (diff K i o) = diff K y (f o) := by
    rw [action_diff,mem_cell.mp (p hi)]
  rw [sum_congr rfl e,sum_const]

theorem Former.separate (m : Former δ r) (irr : Irred K δ)
    (he : E ∈ images δ r) (hf : F ∈ images δ r) (n : E ≠ F) :
    ∃ w, rk δ w = r ∧
     (E ∉ live (images δ r) (run δ w) ∨ F ∉ live (images δ r) (run δ w)) ∧
     (∀ z, E ⊆ cell (run δ w) z → F ⊆ cell (run δ w) z → False) := by
  have a := uniform he
  have b := uniform hf
  have hr := m.large
  obtain ⟨o,_⟩ := card_pos.mp (by omega : 0 < E.card)
  obtain ⟨w,h,nz⟩ := m.detect irr (sub_ne_zero.mpr (vector_ne K o (a.trans b.symm) n))
  rw [map_sub,sub_ne_zero] at nz
  refine ⟨w,h,?_,?_⟩
  · by_contra! bad
    exact nz ((live_vector K o m h bad.1).trans (live_vector K o m h bad.2).symm)
  intro z u v
  rw [mono_vector K o u,mono_vector K o v,a,b] at nz
  exact nz rfl

theorem Former.linear (m : Former δ r) (irr : Irred K δ) :
    Linear (images δ r) r := by
  refine ⟨fun _ ↦ uniform,?_⟩
  intro E he F hf n
  obtain ⟨w,h,j,no⟩ := m.separate irr he hf n
  by_contra! b
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp b
  obtain ⟨e,u⟩ := mem_inter.mp hx
  obtain ⟨d,v⟩ := mem_inter.mp hy
  have eq : run δ w x = run δ w y := by
    rcases j with a|a
    · exact (mem_cell.mp (dead he a e d)).symm
    exact (mem_cell.mp (dead hf a u v)).symm
  have kill (X : Finset Q) (a : X ∈ images δ r) (s : x ∈ X) (t : y ∈ X) :
      X ⊆ cell (run δ w) (run δ w x) := by
    apply dead a _ s
    intro p
    have q := (m.test h).test X a (mem_live.mp p).2
    have inj : Set.InjOn (run δ w) ↑X :=
      card_image_iff.mp (by rw [q,(m.test h).rank,uniform a])
    exact ne (inj s t eq)
  exact no _ (kill E he e d) (kill F hf u v)

theorem Former.hasMono (m : Former δ r) (irr : Irred K δ) :
    ∃ w, rk δ w = r ∧ ∃ y ∈ colours (run δ w), (mono (images δ r) (run δ w) y).Nonempty := by
  obtain ⟨E,a,F,b,n,x,hx⟩ := m.overlap irr.simple
  obtain ⟨w,h,j,_⟩ := m.separate irr a b n
  refine ⟨w,h,run δ w x,mem_colours.mpr ⟨x,rfl⟩,?_⟩
  rcases j with u|u
  · exact ⟨E,mem_mono.mpr ⟨a,dead a u (mem_inter.mp hx).1⟩⟩
  exact ⟨F,mem_mono.mpr ⟨b,dead b u (mem_inter.mp hx).2⟩⟩

theorem Former.generalBound (m : Former δ r) (irr : Irred K δ) :
    2*r ≤ Fintype.card Q + 1 :=
  (m.linear irr).half (m.multiple irr.simple)

end Design

end Cerny104

