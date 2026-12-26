/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GaugeTransport157

/-!
# General transport laws — Two successive extensions at the same scale
-/

@[expose] public section

noncomputable section

namespace Cerny157.Gauge

open Cerny156.Rigid (holds forced_app force_point access force_one frameBudget graphBudget doubling slow)

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Law δ} {W B Y : Finset Q} {a b x y z : Q} {u p v q w : List A}
  {h j k L H M U t s c d n r : ℕ}

/-- Choose one set which misses the centre's open neighbourhood but gives
many neighbours for every earlier neighbour of that centre. The short
auxiliary prefix used in proving coverage may depend on the neighbour. -/
theorem Span.extend (g : Span δ 𝒞 W c H U L r d)
    (sc : TransitiveAction δ) (must : holds δ W U)
    (nw : W.Nonempty) (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (no : ∀ y, ¬ 𝒞.rel L y y) (pair : Link 𝒞 a b)
    (pl : p.length ≤ 4*c) (ix : x ∈ forced δ W p) :
    ∃ q : List A, ∃ B : Finset Q, q.length ≤ p.length + 3*c ∧
      forced δ W p ⊆ forced δ W q ∧ B ⊆ forced δ W q ∧ B.card ≤ d ∧
      Disjoint B (adj δ 𝒞 (H+2*U) x) ∧
      ∀ y ∈ forced δ W p, y ∈ adj δ 𝒞 H x →
        48*d ≤ 50*(B ∩ adj δ 𝒞 (H+2*U) y).card := by
  have bn := g.big
  have bs := g.small
  obtain ⟨w, Y, wl, sub, many, few⟩ := g.witness sc must nw rp density no b
  obtain ⟨v, vl, eq⟩ := access sc (must.here (by omega : p.length ≤ U) ix) a
  let f := v ++ p
  have fl : f.length ≤ 5*c := by unfold f; rw [List.length_append]; omega
  have fix : run δ f a = x := eq
  have fw : Y ⊆ forced δ W w := sub.trans inter_subset_left
  have nb : Y ⊆ adj δ 𝒞 (H+U) b := sub.trans inter_subset_right
  refine ⟨w ++ f, go δ Y f, by unfold f; simp only [List.length_append]; omega,
    (forced_more δ W v p).trans (forced_more δ W w f),
    (go_mono δ fw f).trans (forced_app ..), (go_le ..).trans few, ?_, ?_⟩
  · refine disjoint_left.mpr ?_
    intro z hz m
    obtain ⟨y, iy, rfl⟩ := mem_go.mp hz
    rw [← fix] at m
    have ay := adj_lift m (by omega : H+2*U + f.length ≤ H+3*U)
    have by' := adj_mono (by omega : H+U ≤ H+3*U) b (nb iy)
    exact g.no_self no le_rfl y (bridge pair ay by')
  · intro y hy my
    have hyp : y ∈ out δ (w ++ f) := by
      unfold f
      rw [← List.append_assoc]
      exact must.before (by rw [List.length_append]; omega :
        (w ++ v).length + p.length ≤ U) hy
    rw [out_append] at hyp
    obtain ⟨z, iz, fac⟩ := mem_go.mp hyp
    rw [← fac, ← fix] at my
    have az := adj_lift my (by omega : H + f.length ≤ H+U)
    obtain ⟨q, ql, pq⟩ := force_one sc nw iz
    have sy : Y ⊆ forced δ W (q ++ w) ∩ adj δ 𝒞 (H+U) z :=
      subset_inter (fw.trans (forced_more ..)) (fun _ i ↦ bridge pair az (nb i))
    have h := g.travel sc must nw rp density no
      (by rw [List.length_append]; omega : (q ++ w).length ≤ 3*c) pq sy le_rfl fl
    rw [fac, show H+U+U=H+2*U by omega] at h
    omega

/-- Two witnesses jointly attached to a triangle require more distinct
neighbours at its third vertex than the common upper bound permits. -/
theorem Span.triangle (g : Span δ 𝒞 W c H U L r d)
    (sc : TransitiveAction δ) (must : holds δ W U)
    (nw : W.Nonempty) (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (no : ∀ y, ¬ 𝒞.rel L y y) (pair : Link 𝒞 a b)
    (pl : p.length ≤ c) (ix : x ∈ forced δ W p) (iy : y ∈ forced δ W p)
    (iz : z ∈ forced δ W p) (xy : y ∈ adj δ 𝒞 H x)
    (xz : z ∈ adj δ 𝒞 H x) (yz : z ∈ adj δ 𝒞 H y) : False := by
  obtain ⟨q, B, l, s, ib, cb, _, cov⟩ := g.extend sc must nw rp density no pair
    (by omega : p.length ≤ 4*c) ix
  obtain ⟨w, E, m, t, ie, _, dis, oth⟩ := g.extend sc must nw rp density no pair
    (by omega : q.length ≤ 4*c) (s iy)
  let NZ := adj δ 𝒞 (H+2*U) z
  let NY := adj δ 𝒞 (H+2*U) y
  let Y := (B ∩ NY) ∩ (B ∩ NZ)
  let X := E ∩ NZ
  have loY : 46*d ≤ 50*Y.card := by
    have m₁ : 48*d ≤ 50*(B ∩ NY).card := cov _ iy xy
    have m₂ : 48*d ≤ 50*(B ∩ NZ).card := cov _ iz xz
    have b₁ : (B ∩ NY ∪ B ∩ NZ).card ≤ B.card :=
      card_le_card (union_subset inter_subset_left inter_subset_left)
    have eq := card_inter_add_card_union (B ∩ NY) (B ∩ NZ)
    unfold Y
    omega
  have loX : 48*d ≤ 50*X.card := oth _ (s iz) yz
  have nd : Disjoint X Y :=
    dis.mono inter_subset_left (inter_subset_left.trans inter_subset_right)
  have sub : X ∪ Y ⊆ forced δ W w ∩ NZ :=
    union_subset (inter_subset_inter ie (Subset.refl _))
      (inter_subset_right.trans (inter_subset_inter (ib.trans t) (Subset.refl _)))
  have hi := (card_le_card sub).trans
    (near_peak (by omega : w.length ≤ 16*c) (t (s iz))
      (by omega : H+2*U ≤ H+3*U))
  rw [card_union_of_disjoint nd] at hi
  have top := g.inner
  have pos := g.lo
  omega

#print axioms Span.extend
#print axioms Span.triangle

end Cerny157.Gauge
