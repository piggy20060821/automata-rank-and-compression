/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RigidLocal156

/-!
# Local transport for compulsory points at a common suffix
-/

@[expose] public section

noncomputable section

namespace Cerny156.Rigid

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Finset Q → Prop} {W B Y : Finset Q} {a b x y z : Q} {u p v q w : List A}
  {h j k L H M U t s c d n r : ℕ}

/-- The repeated image only needs to contain the common suffix, throughout
the actual trajectory. Extra prefixes need no periodicity. -/
theorem repeat_frame (must : holds δ W t)
    (core : B ⊆ forced δ W p ∩ around δ 𝒞 h x)
    (pref : p <:+ q) (ret : p <:+ v)
    (back : run δ v (run δ u x) = x)
    (time : q.length + s * (u.length + v.length) ≤ t)
    (cap : h + s * (u.length + v.length) ≤ L) :
    s * (B.card - (live δ 𝒞 B x u L).card) + B.card ≤
      (slice δ 𝒞 q (h + s * (u.length + v.length)) x).card := by
  have sub (w : List A) (ww : p <:+ w) (a : w.length ≤ t) (j : ℕ) (b : h ≤ j) :
      B ⊆ slice δ 𝒞 w j x := by
    obtain ⟨l, rfl⟩ := ww
    intro y hy
    obtain ⟨e, f⟩ := mem_inter.mp (core hy)
    exact mem_inter.mpr ⟨must.before (by simpa using a : l.length + p.length ≤ t) e,
      around_mono b _ f⟩
  induction s generalizing q with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at time ⊢
    exact card_le_card (sub q pref time h le_rfl)
  | succ s ih =>
    rw [Nat.succ_mul] at time cap
    rw [Nat.succ_mul, Nat.succ_mul s (u.length + v.length)]
    let j := h + s * (u.length + v.length)
    have first := slice_loss (u := u) (L := L) (h := j + v.length)
      (sub q pref (by omega)
        (h + (s * (u.length + v.length) + (u.length + v.length))) (by omega))
      (by unfold j; omega) (by unfold j; omega)
    have last := slice_le (δ := δ) (𝒞 := 𝒞) (p := q ++ u) (x := run δ u x)
      (u := v) (h := j) (L := j + v.length) le_rfl
    rw [back] at last
    have tail := ih (q := q ++ u ++ v) (ret.trans (List.suffix_append _ _))
      (by simp only [List.length_append]; omega) (by omega)
    change s * _ + B.card ≤ (slice δ 𝒞 _ j x).card at tail
    omega

theorem force_one (sc : TransitiveAction δ) (nw : W.Nonempty) (hx : x ∈ out δ p) :
    ∃ q, q.length ≤ Fintype.card Q ∧ x ∈ forced δ W (q ++ p) := by
  obtain ⟨y, rfl⟩ := in_range.mp hx
  obtain ⟨z, hz⟩ := nw
  obtain ⟨q, l, e⟩ := sc.short z y
  refine ⟨q, by omega, forced_self _ _ _ (mem_go.mpr ⟨z, hz, ?_⟩)⟩
  rw [run_cat, Function.comp_apply, e]

theorem force_point (sc : TransitiveAction δ) (nw : W.Nonempty) (x : Q) :
    ∃ q, q.length ≤ Fintype.card Q ∧ x ∈ forced δ W q := by
  obtain ⟨z, hz⟩ := nw
  obtain ⟨q, l, e⟩ := sc.short z x
  exact ⟨q, by omega, forced_self _ _ _ (mem_go.mpr ⟨z, hz, e⟩)⟩

theorem access (sc : TransitiveAction δ) (hx : x ∈ out δ p) (y : Q) :
    ∃ q, q.length ≤ Fintype.card Q ∧ run δ (q ++ p) y = x := by
  obtain ⟨z, rfl⟩ := in_range.mp hx
  obtain ⟨q, l, e⟩ := sc.short y z
  exact ⟨q, by omega, by rw [run_cat, Function.comp_apply, e]⟩

/-- The upper bound controls an open neighbourhood. The centre is another
compulsory label, so mergers onto the centre also spend budget. -/
theorem open_loss (must : holds δ W t)
    (core : B ⊆ forced δ W p ∩ net δ 𝒞 h x) (root : x ∈ forced δ W p)
    (no : x ∉ net δ 𝒞 h x)
    (back : run δ (v ++ p) (run δ u x) = x)
    (time : (q ++ p).length + s * (u.length + (v ++ p).length) ≤ t)
    (cap : h + s * (u.length + (v ++ p).length) ≤ L)
    (top : (out δ (q ++ p) ∩ net δ 𝒞 L x).card ≤ d) :
    s * (B.card - (go δ B u ∩ net δ 𝒞 L (run δ u x)).card) + B.card ≤ d := by
  have sub : insert x B ⊆ forced δ W p ∩ around δ 𝒞 h x := by
    apply insert_subset (mem_inter.mpr ⟨root, mem_insert_self ..⟩)
    intro z hz
    obtain ⟨i, a⟩ := mem_inter.mp (core hz)
    exact mem_inter.mpr ⟨i, mem_insert_of_mem a⟩
  have e := repeat_frame must sub (List.suffix_append q p) (List.suffix_append v p)
    back time cap
  have e₁ : slice δ 𝒞 (q ++ p) (h + s * (u.length + (v ++ p).length)) x ⊆
      insert x (out δ (q ++ p) ∩ net δ 𝒞 L x) := by
    intro z hz
    obtain ⟨i, m⟩ := mem_inter.mp hz
    rcases mem_insert.mp m with j | j
    · exact mem_insert.mpr (.inl j)
    · exact mem_insert_of_mem (mem_inter.mpr ⟨i, net_mono cap _ j⟩)
  have e₂ : live δ 𝒞 (insert x B) x u L ⊆
      insert (run δ u x) (go δ B u ∩ net δ 𝒞 L (run δ u x)) := by
    intro z hz
    obtain ⟨i, m⟩ := mem_inter.mp hz
    by_cases j : z = run δ u x
    · exact mem_insert.mpr (.inl j)
    obtain ⟨y, h₁, h₂⟩ := mem_go.mp i
    have h₃ : y ∈ B := (mem_insert.mp h₁).resolve_left fun eq ↦ j (h₂ ▸ congrArg _ eq)
    exact mem_insert_of_mem (mem_inter.mpr ⟨mem_go.mpr ⟨y, h₃, h₂⟩,
      (mem_insert.mp m).resolve_left j⟩)
  have s₁ := (card_le_card e₁).trans (card_insert_le ..)
  have s₂ := (card_le_card e₂).trans (card_insert_le ..)
  rw [card_insert_of_notMem (show x ∉ B from fun j ↦ no (mem_inter.mp (core j)).2)] at e
  have s₃ : B.card - (go δ B u ∩ net δ 𝒞 L (run δ u x)).card ≤
      B.card + 1 - (live δ 𝒞 (insert x B) x u L).card := by omega
  have := Nat.mul_le_mul_left s s₃
  omega

#print axioms open_loss

end Cerny156.Rigid
