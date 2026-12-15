/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Bin117

/-!
# Inputs of the two-colouring estimate on one range of degrees
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d m n D : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}
    {L R : ℕ → Q}

def earlier (J : Finset ℕ) (i : ℕ) := J.filter fun j ↦ j<i

def positive (E : ℕ → Finset Q) (J : Finset ℕ) (S : Finset Q) :=
  J.filter (fun j ↦ E j ⊆ S)

structure Slice (E : ℕ → Finset Q) (N : ℕ → Q → Finset Q)
    (K : ℕ → ℕ) (C : ℕ → Finset Q) (I : Finset ℕ) (Y : Finset Q)
    (L R : ℕ → Q) (k h : ℕ) : Prop where
  chain : Run E N K C I Y h h h
  ends : ∀ i ∈ I, E i = {L i,R i}
  rangeK : ∀ i ∈ I, 2*k ≤ K i ∧ K i < 8*k
  prior_pos : ∀ i ∈ I, (positive E (earlier I i) (C i)).card ≤ 2*(h*h)

omit [Fintype Q]

theorem Slice.left (H : Slice E N K C I Y L R k h) (mi : i ∈ I) : L i ∈ E i := by
  rw [H.ends _ mi]
  simp

theorem Slice.right (H : Slice E N K C I Y L R k h) (mi : i ∈ I) : R i ∈ E i := by
  rw [H.ends _ mi]
  simp

theorem Slice.mono_le (H : Slice E N K C I Y L R k h) (mi : i ∈ I) :
    mono (N i) (C i) Y ≤ 8*h*k + 6*(h*h) := by
  apply (H.chain.budget _ mi).trans
  have u := Nat.mul_le_mul_left h (H.rangeK i mi).2.le
  nlinarith only [u]

theorem Slice.few (H : Slice E N K C I Y L R k h) (mi : i ∈ I) (hx : x ∈ E i) :
    (same (N i) (C i) x).card ≤ h := by
  have c := H.chain.cap i mi _ (H.chain.ground _ mi hx)
  have h' := H.chain.outside i mi _ hx
  have := card_sdiff_add_card_inter (N i x) (C i)
  have ss : same (N i) (C i) x ⊆ N i x ∩ C i := by
    intro y my
    obtain ⟨u,s⟩ := mem_filter.mp my
    exact mem_inter.mpr ⟨u,s.mp (H.chain.pivot _ mi hx)⟩
  exact (card_le_card ss).trans (by omega)

theorem Slice.old_charge (H : Slice E N K C I Y L R k h) (mi : i ∈ I) (hp : 0<h) :
    (inside E (earlier I i) (C i)).card ≤ 8*h*k + 6*(h*h) := by
  have old := H.chain.mono_charge (filter_subset (fun j ↦ j<i) I) mi
    (fun _ m ↦ (mem_filter.mp m).2.le) (C i)
  have m := H.mono_le mi
  have ht := Nat.mul_le_mul hp hp
  change 2*(inside E (earlier I i) (C i)).card ≤ _ at old
  omega

theorem Slice.sharing (H : Slice E N K C I Y L R k h) (mi : i ∈ I) (hx : x ∈ E i)
    (old : J ⊆ inside E (earlier I i) (C i)) : (touches E J x).card ≤ h := by
  have s (j : ℕ) (mj : j ∈ J) : j ∈ I :=
    (mem_filter.mp (mem_filter.mp (old mj)).1).1
  apply le_trans _ (H.few mi hx)
  apply H.chain.inject ((filter_subset ..).trans (show J ⊆ I from fun _ mj ↦ s _ mj))
  intro j g
  obtain ⟨mj,a⟩ := mem_filter.mp g
  obtain ⟨f,b⟩ := mem_filter.mp (old mj)
  obtain ⟨_,l⟩ := mem_filter.mp f
  obtain ⟨y,my,eq⟩ := other_end (H.chain.pair _ (s _ mj)) a
  have near := H.chain.prior _ mi _ (s _ mj) l _ a my
  refine ⟨y,mem_filter.mpr ⟨near,?_⟩,eq⟩
  rcases b with b|b
  · exact iff_of_true (b a) (b my)
  exact iff_of_false (disjoint_left.mp b a) (disjoint_left.mp b my)

end Cerny117
