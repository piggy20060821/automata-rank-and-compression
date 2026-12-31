/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Singles114
public import Drop112

/-!
# Exact thresholds with overshooting and arbitrary attainable upper ranks
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

/-- A word may pass all remaining levels at once by beating the requested target. -/
def reaches (δ : A → Q → Q) (z : List A) (i : ℕ) (w : List A) :=
  (out δ w).card ≤ (out δ z).card ∨ (out δ w).card+i ≤ Fintype.card Q

/-- Keep a witness z rather than assuming that all integer ranks occur. -/
structure Prices (δ : A → Q → Q) (z : List A) (p : ℕ → ℕ) : Prop where
  witness : ∀ i, ∃ w, w.length = p i ∧ reaches δ z i w
  minimal : ∀ i w, reaches δ z i w → p i ≤ w.length

variable {z' : List A} {p : ℕ → ℕ}

theorem get_prices (δ : A → Q → Q) (z' : List A) : ∃ p, Prices δ z' p := by
  classical
  have avail (i : ℕ) : ∃ t : ℕ, ∃ w : List A, w.length = t ∧ reaches δ z' i w :=
    ⟨z'.length,z',rfl,.inl le_rfl⟩
  exact ⟨fun i ↦ Nat.find (avail i), fun i ↦ Nat.find_spec (avail i),
    fun i w hw ↦ Nat.find_min' (avail i) ⟨w,rfl,hw⟩⟩

theorem Prices.finish (P : Prices δ z' p) :
    ∃ w : List A, w.length = p (Fintype.card Q) ∧ (out δ w).card ≤ (out δ z').card := by
  obtain ⟨w,h,s⟩ := P.witness (Fintype.card Q)
  refine ⟨w,h,?_⟩
  rcases s with s|s <;> omega

theorem Prices.at_word (P : Prices δ z' p) (v : List A) :
    p (Fintype.card Q-(out δ v).card) ≤ v.length := by
  apply P.minimal
  exact .inr (by have := card_le_univ (out δ v); omega)

theorem Prices.stop (P : Prices δ z' p) (rise : p i < p (i+1)) :
    ∃ w : List A, w.length = p i ∧ (out δ z').card < (out δ w).card ∧
      (out δ w).card+i = Fintype.card Q := by
  obtain ⟨w,m,t⟩ := P.witness i
  have no : ¬reaches δ z' (i+1) w := fun a ↦ (not_lt.mpr (P.minimal _ _ a)) (by omega)
  unfold reaches at no t
  refine ⟨w,m,?_⟩
  omega

theorem Prices.upgrade (P : Prices δ z' p) (paid : w.length = p i)
    (size : (out δ w).card+i = Fintype.card Q)
    (less : (out δ v).card < (out δ w).card) (cost : v.length ≤ w.length+L) :
    p (i+1) ≤ p i + L :=
  (P.minimal _ v (.inr (by omega))).trans (by omega)

/-- A positive gap produces an actual compression problem at precisely the
asserted rank. This is the only place where we choose a shortest prefix. -/
theorem Prices.stage (P : Prices δ z' p) (sz : 0 < Fintype.card Q) (rise : p i < p (i+1)) :
    2 ≤ Fintype.card Q-i ∧ ∃ L T E, Trail δ (Fintype.card Q-i) L T E ∧
      p (i+1) ≤ p i + L := by
  obtain ⟨w,c,l,r⟩ := P.stop rise
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp sz
  have h : 0 < (out δ z').card := card_pos.mpr ⟨_,run_mem (mem_univ x) ..⟩
  have less : (go δ (out δ w) z').card < (out δ w).card :=
    (card_le_card (go_sub ..)).trans_lt l
  obtain ⟨u,d,T,E,g⟩ := trail_exists (X:=out δ w) ⟨z',less⟩
  have exactSize : (out δ w).card = Fintype.card Q-i := by omega
  refine ⟨by omega,u.length,T,E,exactSize ▸ g,?_⟩
  exact P.upgrade (v:=w++u) c r (by rwa [out_append]) (by rw [List.length_append])

theorem Prices.standard (P : Prices δ z' p) (sz : 0 < Fintype.card Q) (i : ℕ) :
    p (i+1) ≤ p i + (i+2).choose 2 := by
  by_cases grow : p i < p (i+1)
  · obtain ⟨size,L,T,E,G,l⟩ := P.stage sz grow
    have r := G.standard size
    rw [show Fintype.card Q-(Fintype.card Q-i) = i by omega] at r
    omega
  omega

/-- If any state must occur in every full image, a real state path suffices.
This deliberately uses the simpler, weaker part of the round 101 argument. -/
theorem Prices.required (P : Prices δ z' p) (sc : TransitiveAction δ)
    (fixed : ∀ u, x ∈ out δ u) (i : ℕ) : p (i+1) ≤ p i + Fintype.card Q := by
  by_cases grow : p i < p (i+1)
  · obtain ⟨w,c,l,r⟩ := P.stop grow
    have small : (out δ (z'++w)).card < (out δ w).card := by
      rw [out_append]
      exact (go_le ..).trans_lt l
    obtain ⟨y,my,ny⟩ := not_subset.mp
      (show ¬out δ w ⊆ out δ (z'++w) from fun h ↦ (not_le.mpr small) (card_le_card h))
    obtain ⟨v,d,f⟩ := sc.short y x
    apply P.upgrade (v:=w++v) c r _ (by rw [List.length_append]; omega)
    have member := fixed ((z'++w)++v)
    rw [out_append] at member ⊢
    obtain ⟨q,mq,eq⟩ := mem_go.mp member
    have qsub : q ∈ out δ w := by
      rw [out_append] at mq
      exact go_sub _ _ _ mq
    apply lt_of_le_of_ne (go_le ..)
    intro same
    exact ny ((go_inj same.ge qsub my (eq.trans f.symm)) ▸ mq)
  omega

end Cerny114
