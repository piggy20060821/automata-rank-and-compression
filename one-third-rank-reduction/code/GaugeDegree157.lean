/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GaugeFrame157

/-!
# General transport laws — A degree comparison between compulsory and reachable neighbourhoods
-/

@[expose] public section

noncomputable section

namespace Cerny157.Gauge

open Cerny156.Rigid (holds forced_app force_point access force_one frameBudget graphBudget doubling slow)

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Law δ} {W B Y : Finset Q} {a b x y z : Q} {u p v q w : List A}
  {h j k L H M U t s c d n r : ℕ}

open scoped Classical

/-- A maximum over short words. The alphabet need not be finite. -/
def peak (δ : A → Q → Q) (𝒞 : Law δ) (W : Finset Q) (j h : ℕ) : ℕ :=
  Nat.findGreatest (fun d ↦ ∃ (p : List A) (x : Q), p.length ≤ j ∧ x ∈ forced δ W p ∧
    (forced δ W p ∩ adj δ 𝒞 h x).card = d) (Fintype.card Q)

theorem peak_upper (δ : A → Q → Q) (𝒞 : Law δ)
    (W : Finset Q) (j h : ℕ) : peak δ 𝒞 W j h ≤ Fintype.card Q :=
  Nat.findGreatest_le _

theorem near_peak (hp : p.length ≤ j) (hx : x ∈ forced δ W p) (le : h ≤ H) :
    (forced δ W p ∩ adj δ 𝒞 h x).card ≤ peak δ 𝒞 W j H := by
  apply le_trans (card_le_card (inter_subset_inter (Subset.refl _) (adj_mono le x)))
  exact Nat.le_findGreatest (card_le_univ _) ⟨p, x, hp, hx, rfl⟩

theorem has_peak (δ : A → Q → Q) (𝒞 : Law δ)
    (nw : W.Nonempty) (j h : ℕ) :
    ∃ (p : List A) (x : Q), p.length ≤ j ∧ x ∈ forced δ W p ∧
        (forced δ W p ∩ adj δ 𝒞 h x).card = peak δ 𝒞 W j h := by
  obtain ⟨x, ix⟩ := nw
  unfold peak
  apply Nat.findGreatest_spec (P := fun d ↦ ∃ (p : List A) (x : Q), p.length ≤ j ∧
    x ∈ forced δ W p ∧ (forced δ W p ∩ adj δ 𝒞 h x).card = d)
    (card_le_univ (forced δ W [] ∩ adj δ 𝒞 h x))
  exact ⟨[], x, Nat.zero_le _, forced_root δ W [] ix, rfl⟩

theorem peak_mono (nw : W.Nonempty) (le : j ≤ k) (e : h ≤ H) :
    peak δ 𝒞 W j h ≤ peak δ 𝒞 W k H := by
  obtain ⟨p, x, hp, hx, eq⟩ := has_peak δ 𝒞 nw j h
  exact eq ▸ near_peak (hp.trans le) hx e

theorem origin_degree (sc : TransitiveAction δ) (nw : W.Nonempty)
    (density : Fintype.card Q ≤ r * W.card) (𝒞 : Law δ) (h : ℕ) :
    ∃ y ∈ W, (adj δ 𝒞 h y).card ≤ r * peak δ 𝒞 W (Fintype.card Q) h := by
  obtain ⟨y, hy, lo⟩ := exists_min_image W (fun z ↦ (adj δ 𝒞 h z).card) nw
  refine ⟨y, hy, Nat.le_of_mul_le_mul_left ?_ (card_pos.mpr nw)⟩
  let n := Fintype.card Q
  have count : W.card * (adj δ 𝒞 h y).card ≤
      (univ : Finset Q).card * peak δ 𝒞 W n h := by
    apply card_mul_le_card_mul (fun z x ↦ x ∈ adj δ 𝒞 h z)
    · intro z hz
      simpa [bipartiteAbove] using lo z hz
    · intro x _
      obtain ⟨u, hu, hx⟩ := force_point sc nw x
      apply le_trans _ (near_peak hu hx (le_refl h))
      apply card_le_card
      intro z hz
      obtain ⟨i, m⟩ := mem_filter.mp hz
      exact mem_inter.mpr ⟨forced_root _ _ _ i, member.mpr (𝒞.sym (member.mp m))⟩
  rw [card_univ] at count
  apply count.trans
  rw [← Nat.mul_assoc, Nat.mul_comm W.card]
  exact Nat.mul_le_mul_right _ density

/-- Calibrate at a preimage of the chosen centre. Only the displayed
witness q depends on the centre. -/
theorem calibrate (sc : TransitiveAction δ) (nw : W.Nonempty)
    (density : Fintype.card Q ≤ r * W.card) (𝒞 : Law δ)
    (hx : x ∈ out δ p) (time : h + p.length + Fintype.card Q ≤ H) :
    ∃ q : List A, q.length ≤ Fintype.card Q ∧
     (out δ (q ++ p) ∩ adj δ 𝒞 h x).card ≤ r * peak δ 𝒞 W (Fintype.card Q) H := by
  obtain ⟨y, _, lo⟩ := origin_degree sc nw density 𝒞 H
  obtain ⟨q, l, e⟩ := access sc hx y
  refine ⟨q, l, ?_⟩
  rw [inter_comm, ← e]
  have a := adj_onto δ 𝒞 y (w := q ++ p) (t := h) (L := H)
    (by rw [List.length_append]; omega)
  exact (card_le_card a).trans ((go_le ..).trans lo)

theorem peak_bound (sc : TransitiveAction δ) (must : holds δ W t)
    (nw : W.Nonempty) (density : Fintype.card Q ≤ r * W.card) (𝒞 : Law δ)
    (len : j + Fintype.card Q ≤ t) (cap : h + j + Fintype.card Q ≤ H) :
    peak δ 𝒞 W j h ≤ r * peak δ 𝒞 W (Fintype.card Q) H := by
  obtain ⟨p, x, hp, hx, eq⟩ := has_peak δ 𝒞 nw j h
  obtain ⟨q, l, b⟩ := calibrate sc nw density 𝒞
    (must.here (by omega : p.length ≤ t) hx) (h := h) (H := H) (by omega)
  rw [← eq]
  exact (card_le_card (inter_subset_inter (must.before (by omega : q.length + p.length ≤ t))
    (Subset.refl _))).trans b

#print axioms peak_bound

end Cerny157.Gauge
