/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RigidLift156

/-!
# A local two-point bound on any later image
-/

@[expose] public section

noncomputable section

namespace Cerny156.Rigid

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Finset Q → Prop} {W B Y : Finset Q} {a b x y z : Q} {u p v q w : List A}
  {h j k L H M U t s c d n r : ℕ}

variable {m K : ℕ}

/-- If every short prepend still leaves at least j points of B then a
single set of short suffix marks can represent j of them together. -/
theorem force_many (sc : TransitiveAction δ) (nw : W.Nonempty)
    (sure : ∀ q : List A, q.length + Fintype.card Q ≤ j * Fintype.card Q →
      j ≤ (B ∩ out δ (q ++ p)).card) :
    ∃ (q : List A) (Y : Finset Q), q.length ≤ j * Fintype.card Q ∧ Y.card = j ∧
      Y ⊆ B ∩ go δ (forced δ W q) p := by
  induction j with
  | zero => exact ⟨[], ∅, by simp, by simp, empty_subset _⟩
  | succ j ih =>
    rw [Nat.succ_mul] at sure ⊢
    obtain ⟨q, Y, ql, yc, ys⟩ := ih fun w wl ↦
      Nat.le_of_succ_le (sure w (by omega))
    have less : Y.card < (B ∩ out δ (q ++ p)).card := by
      rw [yc]; exact sure q (by omega)
    obtain ⟨x, i, no⟩ := exists_mem_notMem_of_card_lt_card less
    obtain ⟨ix, ip⟩ := mem_inter.mp i
    rw [out_append] at ip
    obtain ⟨z, iz, rfl⟩ := mem_go.mp ip
    obtain ⟨v, vl, vz⟩ := force_one sc nw iz
    exact ⟨v ++ q, insert _ Y, by rw [List.length_append]; omega,
      by rw [card_insert_of_notMem no, yc],
      insert_subset (mem_inter.mpr ⟨ix, run_mem vz δ p⟩)
        (ys.trans (inter_subset_inter (Subset.refl _) (go_mono δ (forced_more ..) p)))⟩

/-- A single prepend of cost at most 2n leaves at most two points of
a given clique. Different cliques may need different prepends. -/
theorem local_two (sc : TransitiveAction δ) (must : holds δ W U)
    (nw : W.Nonempty) (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (km : 64*r ≤ k) (mn : Fintype.card Q < 2^m)
    (money : frameBudget r k (3*Fintype.card Q) ≤ U)
    (reach : h + p.length ≤ L)
    (no : ∀ y, ¬ Clash δ 𝒞 (graphBudget (Fintype.card Q) k m (3*Fintype.card Q) L U) y y)
    (pair : 𝒞 {a,b})
    (clique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → y ∈ net δ 𝒞 h x) :
    ∃ q : List A, q.length ≤ 2*Fintype.card Q ∧ (B ∩ out δ (q ++ p)).card ≤ 2 := by
  by_contra! bad
  have many (q : List A) (cost : q.length + Fintype.card Q ≤ 3 * Fintype.card Q) :
      3 ≤ (B ∩ out δ (q ++ p)).card := bad q (by omega)
  obtain ⟨q, Y, ql, yc, ys⟩ := force_many sc nw many
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.mp yc
  obtain ⟨ix, fx⟩ := mem_inter.mp (ys (by simp : x ∈ ({x,y,z} : Finset Q)))
  obtain ⟨iy, fy⟩ := mem_inter.mp (ys (by simp : y ∈ ({x,y,z} : Finset Q)))
  obtain ⟨iz, fz⟩ := mem_inter.mp (ys (by simp : z ∈ ({x,y,z} : Finset Q)))
  obtain ⟨u, iu, rfl⟩ := mem_go.mp fx
  obtain ⟨v, iv, rfl⟩ := mem_go.mp fy
  obtain ⟨w, iw, rfl⟩ := mem_go.mp fz
  exact triangle_free sc must rp density km mn (by omega) money no pair ql iu iv iw
    (net_lift (clique _ ix _ iy xy) reach)
    (net_lift (clique _ ix _ iz xz) reach) (net_lift (clique _ iy _ iz yz) reach)

/-- All cliques are small at once on an image that cannot lose many labels
on any such prepend. -/
theorem width (sc : TransitiveAction δ) (must : holds δ W U)
    (nw : W.Nonempty) (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (km : 64*r ≤ k) (mn : Fintype.card Q < 2^m)
    (money : frameBudget r k (3*Fintype.card Q) ≤ U)
    (reach : h + p.length ≤ L)
    (no : ∀ y, ¬ Clash δ 𝒞 (graphBudget (Fintype.card Q) k m (3*Fintype.card Q) L U) y y)
    (pair : 𝒞 {a,b})
    (calm : Cerny153.Mild δ (2*Fintype.card Q) K p)
    (clique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → y ∈ net δ 𝒞 h x) :
    (B ∩ out δ p).card ≤ K+2 := by
  obtain ⟨q, ql, few⟩ := local_two sc must nw rp density km mn money reach no pair clique
  have le : ((B ∩ out δ p) \ out δ (q ++ p)).card ≤ K :=
    (card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _))).trans (calm q ql)
  have l : ((B ∩ out δ p) ∩ out δ (q ++ p)).card ≤ 2 :=
    (card_le_card (inter_subset_inter inter_subset_left (Subset.refl _))).trans few
  have := card_sdiff_add_card_inter (B ∩ out δ p) (out δ (q ++ p))
  omega

#print axioms force_many
#print axioms local_two
#print axioms width

end Cerny156.Rigid
