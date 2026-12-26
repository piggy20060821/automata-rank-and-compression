/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RigidActivation156

/-!
# Short representatives of simultaneously retained labels
-/

@[expose] public section

noncomputable section

namespace Cerny156.Rigid

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Finset Q → Prop} {W B Y : Finset Q} {a b x y z : Q} {u p v q w : List A}
  {h j k L H M U t s c d n r : ℕ}

variable {m : ℕ}

/-- Each additional choice uses at most n letters. Previously chosen
representatives are retained in the forced part, even when their paths in
the long suffix are very long. -/
theorem force_subset (sc : TransitiveAction δ) (nw : W.Nonempty)
    (sure : ∀ u : List A, u.length + Fintype.card Q ≤ B.card * Fintype.card Q →
      B ⊆ out δ (u ++ p)) :
    ∃ q : List A, q.length ≤ B.card * Fintype.card Q ∧ B ⊆ go δ (forced δ W q) p := by
  induction B using Finset.induction_on with
  | empty => exact ⟨[], Nat.zero_le _, empty_subset _⟩
  | @insert x B notin ih =>
    rw [card_insert_of_notMem notin, Nat.succ_mul] at sure ⊢
    obtain ⟨q, ql, qs⟩ := ih fun u ul ↦
      (subset_insert x B).trans (sure u (by omega))
    have xq := sure q (by omega) (mem_insert_self x B)
    rw [out_append] at xq
    obtain ⟨y, iy, rfl⟩ := mem_go.mp xq
    obtain ⟨v, vl, vy⟩ := force_one sc nw iy
    refine ⟨v ++ q, by rw [List.length_append]; omega, insert_subset
      (run_mem vy δ p) (qs.trans (go_mono δ (forced_more ..) p))⟩

/-- Either a small prepend deletes at least one desired label, or a
bounded number of short routes jointly represent all three labels. -/
theorem lift_three (sc : TransitiveAction δ) (nw : W.Nonempty)
    (sure : ∀ u : List A, u.length ≤ 2*Fintype.card Q →
      x ∈ out δ (u ++ p) ∧ y ∈ out δ (u ++ p) ∧ z ∈ out δ (u ++ p)) :
    ∃ q : List A, q.length ≤ 3*Fintype.card Q ∧
      x ∈ go δ (forced δ W q) p ∧ y ∈ go δ (forced δ W q) p ∧
      z ∈ go δ (forced δ W q) p := by
  let B : Finset Q := {x,y,z}
  have small : B.card ≤ 3 := by
    have a := card_insert_le x ({y,z} : Finset Q)
    have b := card_insert_le y ({z} : Finset Q)
    rw [card_singleton] at b
    unfold B
    omega
  have size := Nat.mul_le_mul_right (Fintype.card Q) small
  have s (u : List A) (ul : u.length + Fintype.card Q ≤ B.card * Fintype.card Q) :
      B ⊆ out δ (u ++ p) := by
    obtain ⟨i, j, k⟩ := sure u (by omega)
    exact insert_subset i (insert_subset j (singleton_subset_iff.mpr k))
  obtain ⟨q, ql, qb⟩ := force_subset sc nw s
  exact ⟨q, ql.trans size, qb (by simp [B]), qb (by simp [B]), qb (by simp [B])⟩

omit [DecidableEq Q] in
theorem no_down {J : ℕ} (no : ∀ y, ¬ Clash δ 𝒞 J y y) (le : L ≤ J) :
    ∀ y, ¬ Clash δ 𝒞 L y y :=
  fun y e ↦ no y (edge.mp (net_mono le _ (edge.mpr ⟨e,e⟩))).1

/-- The suffix p is paid exactly once in graph time, not at each scale.
The statement only assumes that the three labels survive two short
prepends. No condition on W at the length of p is used. -/
theorem late_triangle (sc : TransitiveAction δ) (must : holds δ W U)
    (nw : W.Nonempty) (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (km : 64*r ≤ k) (mn : Fintype.card Q < 2^m)
    (money : frameBudget r k (3*Fintype.card Q) ≤ U)
    (reach : h + p.length ≤ L)
    (no : ∀ y, ¬ Clash δ 𝒞 (graphBudget (Fintype.card Q) k m (3*Fintype.card Q) L U) y y)
    (pair : 𝒞 {a,b})
    (sure : ∀ u : List A, u.length ≤ 2*Fintype.card Q →
      x ∈ out δ (u ++ p) ∧ y ∈ out δ (u ++ p) ∧ z ∈ out δ (u ++ p))
    (xy : y ∈ net δ 𝒞 h x) (xz : z ∈ net δ 𝒞 h x) (yz : z ∈ net δ 𝒞 h y) :
    False := by
  obtain ⟨q, ql, i, j, l⟩ := lift_three sc nw sure
  obtain ⟨v, iv, rfl⟩ := mem_go.mp i
  obtain ⟨s, is, rfl⟩ := mem_go.mp j
  obtain ⟨t, it, rfl⟩ := mem_go.mp l
  exact triangle_free sc must rp density km mn (by omega) money no pair ql iv is it
    (net_lift xy reach) (net_lift xz reach) (net_lift yz reach)

/-- At most two long-word prices are charged to compulsory presence. The
logarithmic overhead from choosing a graph window only multiplies n. -/
theorem late_activation (sc : TransitiveAction δ)
    (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (km : 64*r ≤ k) (mn : Fintype.card Q < 2^m)
    (money : frameBudget r k (3*Fintype.card Q) ≤ U)
    (no : ∀ y, ¬ Clash δ 𝒞 (graphBudget (Fintype.card Q) k m
      (3*Fintype.card Q) (3*p.length + 4*Fintype.card Q) U) y y)
    (pair : 𝒞 {a,b}) (ix : x ∈ W) (xy : x ≠ y) (e : run δ p x = run δ p y) :
    ∃ q : List A, q.length ≤ max U (2*p.length + 4*Fintype.card Q) ∧ ¬ W ⊆ out δ q := by
  by_contra! all
  let t := max U (2*p.length + 4*Fintype.card Q)
  have must : holds δ W t := all
  have early : holds δ W U := fun u l ↦ must u (l.trans (le_max_left _ _))
  have hi : 2*p.length + 4*Fintype.card Q ≤ t := le_max_right _ _
  obtain ⟨q,w,z,ql,wl,fx,fy,fz,zx,zy,xw,zw⟩ := make_triangle sc must ix xy e (by omega)
  have keep (u : List A) (cost : u.length ≤ 2*Fintype.card Q) :
      x ∈ out δ (u ++ q) ∧ y ∈ out δ (u ++ q) ∧ z ∈ out δ (u ++ q) := by
    have s := must.before (by omega : u.length + q.length ≤ t)
    exact ⟨s fx, s fy, s fz⟩
  exact late_triangle sc early ⟨x, ix⟩ rp density km mn money
    (by omega : 2*(p.length+Fintype.card Q) + q.length ≤ 3*p.length + 4*Fintype.card Q)
    no pair keep (clash_of_merger _ xy xw wl) (clash_of_merger _ (Ne.symm zx) zw wl)
    (clash_of_merger _ (Ne.symm zy) (xw.symm.trans zw) wl)

#print axioms force_subset
#print axioms late_triangle
#print axioms late_activation

end Cerny156.Rigid
