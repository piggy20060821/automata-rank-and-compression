/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import FinalLag179

/-!
# A sharp square-root scale obstruction to one-sided compensation
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

structure Single (δ : A → Q → Q) (b : A) (v : List A) (y i : Q)
    (B : Finset Q) (g : Q → ℝ) (e C : ℝ) : Prop where
  nn : 0 ≤ g
  pos : 0 ≤ e
  small : C < 1
  cap : (∑ z ∈ B, g z) ≤ 1+e
  same : ∀ w : List A, w.length ≤ Fintype.card Q → ∀ k ≤ 2*Fintype.card Q,
    onSide B (tap (δ b) (atCut δ (w++v) y) k)
  initial : ∀ w : List A, w.length ≤ Fintype.card Q →
    sideCost g B i (tap (δ b) (atCut δ (w++v) y) 0) ≤ e
  price : ∀ w : List A, w.length ≤ Fintype.card Q → ∀ k ≤ 2*Fintype.card Q,
    sideCost g B i (tap (δ b) (atCut δ (w++v) y) k) ≤ C

theorem Single.diffuse (s : Single δ b v y i B g e C)
    (yes : run δ (t++v) i = y)
    (dark : ∀ z ∈ periodicPts (δ b), run δ (t++v) z ≠ y)
    (j : Q) (hj : j ∈ B) : g j ≤ 2*e := by
  obtain ⟨w,lw,no⟩ := no_partner yes dark j
  by_contra! high
  exact no (one_side s.nn s.pos s.cap (signed_cut _ _ _ _ _) (s.same w lw 0 (Nat.zero_le _))
    (s.initial w lw) hj high)

theorem Single.price_orbit (s : Single δ b v y i B g e C)
    (yes : run δ (t++v) i = y)
    (dark : ∀ z ∈ periodicPts (δ b), run δ (t++v) z ≠ y)
    (defect : (univ \ out δ [b]).card ≤ d) :
    ∃ W : ℝ, 0 ≤ W ∧ 1-C ≤ d*W ∧
      W^2 ≤ W*(2*e) + 2*(Fintype.card Q:ℝ)*C*(2*e) := by
  obtain ⟨w,lw,m,lm,start,last⟩ := marker_last yes dark
  let D := tap (δ b) (atCut δ (w++v) y) m
  let S := sampleSet B D
  have sg : Signed D := signed_cut _ _ _ _ _
  have low : 1-C ≤ ∑ z ∈ S,g z := side_start s.nn sg start (s.price w lw m (by omega))
  have sub (z : Q) (hz : z ∈ S) :
      ∃ j ∈ univ \ out δ [b], ∃ l < Fintype.card Q, (δ b)^[l] j = z := by
    have act : z ∈ field δ b v {y} m :=
      mem_filter.mpr ⟨mem_univ _,y,mem_singleton_self _,w,(mem_filter.mp hz).2⟩
    have step (l : ℕ) : field δ b v {y} l ⊆ field δ b v {y} 0 := by
      induction l with
      | zero => exact Subset.refl _
      | succ l ih => exact (field_fewer δ b v {y} l).trans ih
    exact field_path (step m act)
  obtain ⟨x,U,inside,path,size⟩ := wide_orbit δ b S s.nn sub defect
    ((sub_pos.mpr s.small).trans_le low)
  refine ⟨_,sum_nonneg (s:=U) (fun z _ ↦ s.nn z), low.trans size,?_⟩
  apply rent_orbit s.nn sg s.pos inside _ path
  · intro j _
    have h := last j
    rw [← tap_shift] at h
    exact h
  · intro j hj
    unfold D
    rw [tap_shift]
    exact s.same w lw _ (by omega)
  · intro j hj
    unfold D
    rw [tap_shift]
    exact s.price w lw _ (by omega)
  intro z hz
  exact s.diffuse yes dark z (mem_filter.mp (inside hz)).1

#print axioms Single.diffuse
#print axioms Single.price_orbit

end Cerny179.Priced
