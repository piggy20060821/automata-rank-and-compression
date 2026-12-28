/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mass189

/-!
# A simultaneous finite theorem for all bounded support sizes
-/

@[expose] public section

noncomputable section

namespace Cerny189.Follow

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny188.Charts Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j : ℕ} {p : List A}


open Cerny169

theorem zero_le_bill (B h k e d : ℕ) {a : ℝ} (nn : 0 ≤ θ) (pa : 0 ≤ a) :
    0 ≤ bill189 B h k e d θ a := by
  unfold bill189
  positivity

theorem Library.dichotomy [Nonempty Q] (lib : Library δ z B h k e L)
    (sc : TransitiveAction δ) (frame : R = out δ p)
    (paid₀ : paid δ R σ θ) (pos : 0 < K) (nn : 0 ≤ θ) (ok : chart δ z L G σ)
    (sub : G ⊆ R) (ph : 1 ≤ h) (budget : j*mixingCost (Fintype.card Q)+p.length ≤ B)
    (keep : ∀ w : List A, w.length ≤ j*mixingCost (Fintype.card Q) →
      R.card ≤ (go δ R (w++p)).card + s) (m : ℕ) :
    min ((core δ z L G m).card : ℝ) (R \ core δ z L G m).card ≤
      2*(bill189 B h k e z.length θ (R \ G).card * m + 3*s + R.card/(4:ℝ)^j) := by
  have core_sub : core δ z L G m ⊆ R := Subset.trans (filter_subset ..) sub
  let b := bill189 B h k e z.length θ (R \ G).card
  have nn' : 0 ≤ b := zero_le_bill _ _ _ _ _ nn (Nat.cast_nonneg _)
  have h' (w : List A) (time : w.length ≤ j*mixingCost (Fintype.card Q)) :
      ((sources δ (core δ z L G m) (w++p) (R \ core δ z L G m)).card : ℝ) ≤
        b * m + 2*s := by
    refine lib.escape paid₀ ⟨0,pos⟩ nn ok sub ph ?_ ?_ (keep w time) _
    · rw [List.length_append]
      omega
    rw [go_append]
    exact (go_sub ..).trans frame.ge
  exact (either_mass sc frame core_sub (by positivity) keep h').trans (by
    unfold b
    exact le_of_eq (by ring))

omit [DecidableEq A] in
theorem Flight.wider (a : Flight δ z L U R G E σ) (sub : G ⊆ P) :
    Flight δ z L U R P E σ := by
  refine ⟨a.send,?_⟩
  intro x hx good u hu hit'
  apply a.safe x hx good u hu
  rcases mem_union.mp hit' with bad'|outside'
  · exact mem_union_left _ bad'
  obtain ⟨m,q⟩ := mem_sources.mp outside'
  obtain ⟨xr,p⟩ := mem_sdiff.mp q
  exact mem_union_right _ (mem_sources.mpr ⟨m,mem_sdiff.mpr ⟨xr,fun h ↦ p (sub h)⟩⟩)

/-- The same inputs are excluded at the outset, for every motion in the menu. -/
theorem Library.alternatives (lib : Library δ z B h k e L)
    (paid₀ : paid δ R σ θ) (pos : 0 < K) (nn : 0 ≤ θ) (ok : chart δ z L G σ)
    (sub : G ⊆ R) (mv : menu B h U) (m : ℕ) :
    ∃ X : Finset Q, (X.card : ℝ) ≤
      bill189 B h k e z.length θ (R \ (G \ core δ z L G (m-1))).card * m ∧
      ∀ x ∈ core δ z L G m, x ∉ X →
        let C := cell δ z L G x
        ∀ u ∈ U,
          (∀ a ∈ C, ∀ y ∈ R, run δ (u++z) a = run δ (u++z) y → y ∈ C) ∧
          (go δ R u ⊆ R →
            (Set.InjOn (run δ u) C ∧ Face δ z L G (go δ C u)) ∨
            (C.card = (go δ C u).card * 2 ∧ ∀ a ∈ C, ¬single δ C u a)) := by
  let P := G \ core δ z L G (m-1)
  let i : Fin K := ⟨0,pos⟩
  obtain ⟨E,few,a⟩ := lib.flight paid₀ pos nn mv P
  have b := a.wider (show P ⊆ G from sdiff_subset)
  refine ⟨touched δ z L G E m,?_,?_⟩
  · have c := Nat.cast_le (α:=ℝ) |>.mpr (touched_size ok i E m)
    rw [Nat.cast_mul] at c
    exact c.trans (mul_le_mul_of_nonneg_right few (Nat.cast_nonneg _))
  intro x hx nt C u hu
  obtain ⟨F,_,small⟩ := cell_face ok i hx
  have clean := clean_cell ok i hx nt
  refine ⟨fun _ hx _ hy ↦ b.no_cross ok i sub lib.base F clean hu hx hy,fun back ↦
    b.bifurcate ok i sub F clean hu back ?_⟩
  refine disjoint_left.mpr ?_
  intro y hy cy
  obtain ⟨r,hr,rfl⟩ := mem_go.mp hy
  have mr := sub (F.sub hr)
  have yP := inside mr back (a.safe r mr (disjoint_left.mp clean hr) u hu)
  obtain ⟨g,S,H,p',s'⟩ := mem_filter.mp cy
  exact (mem_sdiff.mp yP).2 (mem_filter.mpr
    ⟨g,S,H,p',s'.trans (Nat.sub_le_sub_right small _)⟩)

end Cerny189.Follow
