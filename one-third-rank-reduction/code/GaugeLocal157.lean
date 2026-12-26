/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Law157

/-!
# General transport laws — Local repetition inside a real image

A walk of the root can lose neighbours both by merging them and by taking them
outside the later closed neighbourhood. Both losses spend the same local budget.
-/

@[expose] public section

noncomputable section

namespace Cerny157.Gauge

open Cerny156.Rigid (holds forced_app force_point access force_one frameBudget graphBudget doubling slow)

open Finset Cerny104 Cerny105 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Law δ} {W B : Finset Q} {x y : Q} {u p v : List A}
  {h k L t s : ℕ}

def around (δ : A → Q → Q) (𝒞 : Law δ) (h : ℕ) (x : Q) : Finset Q :=
  insert x (adj δ 𝒞 h x)

theorem around_mono (le : h ≤ L) (x : Q) :
    around δ 𝒞 h x ⊆ around δ 𝒞 L x :=
  insert_subset_insert x (adj_mono le x)

theorem around_lift (m : run δ u y ∈ around δ 𝒞 h (run δ u x))
    (len : h + u.length ≤ L) : y ∈ around δ 𝒞 L x := by
  induction u generalizing x y L with
  | nil => exact around_mono (by simpa using len : h ≤ L) _ m
  | cons a u ih =>
    have e := ih (x := δ a x) (y := δ a y) (L := h + u.length) m le_rfl
    by_cases xy : x = y
    · exact xy ▸ mem_insert_self _ _
    apply around_mono (by simpa only [List.length_cons, ← Nat.add_assoc] using len :
      h + u.length + 1 ≤ L)
    apply mem_insert_of_mem
    rcases mem_insert.mp e with q | q
    · exact (adj_pulls δ 𝒞 _).same a xy q.symm
    · exact (adj_pulls δ 𝒞 _).pre a q

/-- Closed neighbourhood on a particular reachable image. -/
def slice (δ : A → Q → Q) (𝒞 : Law δ) (p : List A) (h : ℕ) (x : Q) :
    Finset Q :=
  out δ p ∩ around δ 𝒞 h x

theorem slice_push (cost : h + u.length ≤ L) :
    slice δ 𝒞 (p ++ u) h (run δ u x) ⊆ go δ (slice δ 𝒞 p L x) u := by
  intro z hz
  obtain ⟨i, m⟩ := mem_inter.mp hz
  rw [out_append] at i
  obtain ⟨y, hy, rfl⟩ := mem_go.mp i
  exact mem_go.mpr ⟨y, mem_inter.mpr ⟨hy, around_lift m cost⟩, rfl⟩

theorem slice_le (cost : h + u.length ≤ L) :
    (slice δ 𝒞 (p ++ u) h (run δ u x)).card ≤ (slice δ 𝒞 p L x).card :=
  (card_le_card (slice_push cost)).trans (go_le ..)

/-- The part of the current distinguished subset that survives as distinct
neighbours at a subsequent test horizon. -/
def live (δ : A → Q → Q) (𝒞 : Law δ) (B : Finset Q) (x : Q)
    (u : List A) (L : ℕ) : Finset Q :=
  go δ B u ∩ around δ 𝒞 L (run δ u x)

theorem slice_loss (sub : B ⊆ slice δ 𝒞 p k x) (cost : h + u.length ≤ k)
    (cap : h ≤ L) :
    (slice δ 𝒞 (p ++ u) h (run δ u x)).card +
      (B.card - (live δ 𝒞 B x u L).card) ≤ (slice δ 𝒞 p k x).card := by
  have split : slice δ 𝒞 (p ++ u) h (run δ u x) ⊆
      live δ 𝒞 B x u L ∪ go δ (slice δ 𝒞 p k x \ B) u := by
    intro z hz
    obtain ⟨y, hy, eq⟩ := mem_go.mp (slice_push cost hz)
    by_cases b : y ∈ B
    · exact mem_union_left _ (mem_inter.mpr
        ⟨mem_go.mpr ⟨y, b, eq⟩, around_mono cap _ (mem_inter.mp hz).2⟩)
    · exact mem_union_right _ (mem_go.mpr ⟨y, mem_sdiff.mpr ⟨hy, b⟩, eq⟩)
  have j := (card_le_card split).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (go_le ..) _))
  have a := card_sdiff_add_card_eq_card sub
  have b := (card_le_card (inter_subset_left (s₁ := go δ B u)
    (s₂ := around δ 𝒞 L (run δ u x)))).trans (go_le ..)
  unfold live at j ⊢
  omega

/-- Return the root after each test. At every repetition we can pay for all
genuine mergers and all ejections from the enlarged closed neighbourhood.
There is no global degree assumption and no requirement that p be empty. -/
theorem repeat_local (must : holds δ W t) (core : B ⊆ W ∩ around δ 𝒞 h x)
    (back : run δ v (run δ u x) = x)
    (time : p.length + s * (u.length + v.length) ≤ t)
    (cap : h + s * (u.length + v.length) ≤ L) :
    s * (B.card - (live δ 𝒞 B x u L).card) + B.card ≤
      (slice δ 𝒞 p (h + s * (u.length + v.length)) x).card := by
  have sub (w : List A) (a : w.length ≤ t) (j : ℕ) (b : h ≤ j) :
      B ⊆ slice δ 𝒞 w j x := by
    intro y hy
    obtain ⟨e, f⟩ := mem_inter.mp (core hy)
    exact mem_inter.mpr ⟨must w a e, around_mono b _ f⟩
  induction s generalizing p with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at time ⊢
    exact card_le_card (sub p time h le_rfl)
  | succ s ih =>
    rw [Nat.succ_mul] at time cap
    rw [Nat.succ_mul, Nat.succ_mul s (u.length + v.length)]
    let j := h + s * (u.length + v.length)
    have first := slice_loss (u := u) (L := L) (h := j + v.length)
      (sub p (by omega) (h + (s * (u.length + v.length) + (u.length + v.length))) (by omega))
      (by unfold j; omega) (by unfold j; omega)
    have last := slice_le (δ := δ) (𝒞 := 𝒞) (p := p ++ u) (x := run δ u x)
      (u := v) (h := j) (L := j + v.length) le_rfl
    rw [back] at last
    have tail := ih (p := p ++ u ++ v) (by simp only [List.length_append]; omega) (by omega)
    change s * _ + B.card ≤ (slice δ 𝒞 _ j x).card at tail
    omega

#print axioms repeat_local

end Cerny157.Gauge
