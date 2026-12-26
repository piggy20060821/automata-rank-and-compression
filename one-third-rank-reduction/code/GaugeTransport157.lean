/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GaugeDegree157

/-!
# General transport laws — Local preservation of open stars on a common range of two clocks
-/

@[expose] public section

noncomputable section

namespace Cerny157.Gauge

open Cerny156.Rigid (holds forced_app force_point access force_one frameBudget graphBudget doubling slow)

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Law δ} {W B Y : Finset Q} {a b x y z : Q} {u p v q w : List A}
  {h j k L H M U t s c d n r : ℕ}

/-- One choice of the three time parameters works for all the roots and
all the paths in both successive extensions. -/
structure Span (δ : A → Q → Q) (𝒞 : Law δ) (W : Finset Q)
    (c H U L r d : ℕ) : Prop where
  big : Fintype.card Q ≤ c
  budget : 20*c + 100*r*(9*c) ≤ U
  margin : H + 3*U ≤ L
  lo : 0 < d
  exactPeak : peak δ 𝒞 W c H = d
  inner : 32 * peak δ 𝒞 W (16*c) (H+3*U) ≤ 33*d
  outer : peak δ 𝒞 W (Fintype.card Q) L ≤ 2*d

theorem Span.small (b : Span δ 𝒞 W c H U L r d) : 20*c ≤ U := by
  have := b.budget
  omega

theorem Span.no_self (b : Span δ 𝒞 W c H U L r d)
    (no : ∀ y, ¬ 𝒞.rel L y y) (cost : j ≤ H+3*U) (x : Q) :
    x ∉ adj δ 𝒞 j x :=
  fun m ↦ no x (member.mp (adj_mono (cost.trans b.margin) _ m))

theorem Span.travel (b : Span δ 𝒞 W c H U L r d)
    (sc : TransitiveAction δ) (must : holds δ W U)
    (nw : W.Nonempty) (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (no : ∀ y, ¬ 𝒞.rel L y y)
    (pl : p.length ≤ 3*c) (ix : x ∈ forced δ W p)
    (core : B ⊆ forced δ W p ∩ adj δ 𝒞 j x) (jcost : j ≤ H + U)
    (ul : u.length ≤ 5*c) :
    50*B.card ≤ 50*(go δ B u ∩ adj δ 𝒞 (j+U) (run δ u x)).card + d := by
  have bn := b.big
  have bs := b.small
  have ml := b.margin
  have hx := must.here (by omega : p.length ≤ U) ix
  obtain ⟨v, vl, back⟩ := access sc hx (run δ u x)
  obtain ⟨q, ql, qb⟩ := calibrate sc nw density 𝒞 hx
    (h := j+U) (H := L) (by omega)
  have l : u.length + (v ++ p).length ≤ 9*c := by rw [List.length_append]; omega
  have ll := Nat.mul_le_mul_left (100*r) l
  have bill := b.budget
  have eq := open_loss must core ix (b.no_self no (by omega) x) back
    (s := 100*r) (by rw [List.length_append]; omega) (by omega) qb
  let e := B.card - (go δ B u ∩ adj δ 𝒞 (j + U) (run δ u x)).card
  have l₂ : (100*r)*e ≤ r*(2*d) :=
    le_trans (Nat.le_add_right _ _) (eq.trans (Nat.mul_le_mul_left _ b.outer))
  have l₃ : r*(100*e) ≤ r*(2*d) := by rw [← Nat.mul_assoc, Nat.mul_comm r]; exact l₂
  have l₄ := Nat.le_of_mul_le_mul_left l₃ rp
  unfold e at l₄
  omega

/-- Force a star of almost maximum size at the chosen compulsory point. -/
theorem Span.witness (b : Span δ 𝒞 W c H U L r d)
    (sc : TransitiveAction δ) (must : holds δ W U)
    (nw : W.Nonempty) (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (no : ∀ y, ¬ 𝒞.rel L y y) (z : Q) :
    ∃ p : List A, ∃ B : Finset Q, p.length ≤ 2*c ∧
      B ⊆ forced δ W p ∩ adj δ 𝒞 (H+U) z ∧ 49*d ≤ 50*B.card ∧ B.card ≤ d := by
  obtain ⟨v, x, vl, ix, eq⟩ := has_peak δ 𝒞 nw c H
  let Y := forced δ W v ∩ adj δ 𝒞 H x
  obtain ⟨u, ul, ex⟩ := sc.short x z
  have bn := b.big
  have yd : Y.card = d := eq.trans b.exactPeak
  have l := b.travel sc must nw rp density no (p := v) (by omega) ix
    (Subset.refl Y) (by omega) (u := u) (by omega)
  rw [ex, yd] at l
  refine ⟨v ++ u, go δ Y u ∩ adj δ 𝒞 (H+U) z, by rw [List.length_append]; omega,
    inter_subset_inter ?_ (Subset.refl _), by omega, ?_⟩
  · exact (go_mono δ (inter_subset_left) u).trans (forced_app ..)
  · exact (card_le_card inter_subset_left).trans ((go_le ..).trans yd.le)

#print axioms Span.travel
#print axioms Span.witness

end Cerny157.Gauge
