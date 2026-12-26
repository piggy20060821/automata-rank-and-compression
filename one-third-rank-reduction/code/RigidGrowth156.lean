/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RigidCompress156

/-!
# A real short word misses an avoidable compulsory clique on an independent set
-/

@[expose] public section

noncomputable section

namespace Cerny156.Rigid

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154


open Module

/- The private column-space argument from RedirectSpan155, now applied to
a real-valued reading on an arbitrary source set. The long comparison
word only has to avoid the given test, and need not have rank one. -/
variable {Q A : Type*} {δ : A → Q → Q} {f g : Q → ℝ} {H T : ℕ}

private def cols (δ : A → Q → Q) (f : Q → ℝ) (H : ℕ) :=
  Submodule.span ℝ {g | ∃ v : List A, v.length ≤ H ∧ g = f ∘ run δ v}

private theorem inc (b : H ≤ T) : cols δ f H ≤ cols δ f T := by
  apply Submodule.span_mono
  rintro g ⟨v,h,e⟩
  exact ⟨v,h.trans b,e⟩

private theorem next_col (h : g ∈ cols δ f H) (a : A) : g ∘ δ a ∈ cols δ f (H+1) := by
  suffices cols δ f H ≤ (cols δ f (H+1)).comap (LinearMap.funLeft ℝ ℝ (δ a))
      from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨v,b,rfl⟩
  change (f ∘ run δ v) ∘ δ a ∈ cols δ f (H+1)
  exact Submodule.subset_span ⟨a::v,Nat.succ_le_succ b,rfl⟩

private theorem all_col (stop : cols δ f (H+1) ≤ cols δ f H) (v : List A) :
    f ∘ run δ v ∈ cols δ f H := by
  induction v with
  | nil => exact Submodule.subset_span ⟨[],Nat.zero_le _,rfl⟩
  | cons a v ih => exact stop (next_col ih a)

variable [Fintype Q]

private theorem complete (f : Q → ℝ) (δ : A → Q → Q) (v : List A) :
    f ∘ run δ v ∈ cols δ f (Fintype.card Q - 1) := by
  by_contra bad
  have e : f ≠ 0 := by
    intro eq
    apply bad
    have u : f ∘ run δ v = 0 := by rw [eq]; rfl
    rw [u]
    exact Submodule.zero_mem _
  let n := Fintype.card Q
  have grow (i : ℕ) (b : i ≤ n) : i+1 ≤ finrank ℝ (cols δ f i) := by
    induction i with
    | zero =>
      have p : (⊥ : Submodule ℝ (Q → ℝ)) < cols δ f 0 :=
        bot_lt_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr
          ⟨f,Submodule.subset_span ⟨[],le_rfl,rfl⟩,e⟩)
      exact lt_of_le_of_lt (Nat.zero_le _) (Submodule.finrank_lt_finrank_of_lt p)
    | succ i ih =>
      have p : cols δ f i < cols δ f (i+1) := by
        refine ⟨inc (Nat.le_succ _),fun k ↦ bad ?_⟩
        exact inc (show i ≤ n-1 by omega) (all_col k v)
      exact lt_of_le_of_lt (ih (by omega)) (Submodule.finrank_lt_finrank_of_lt p)
  have h : n+1 ≤ finrank ℝ (Q → ℝ) :=
    (grow n le_rfl).trans (Submodule.finrank_le _)
  rw [finrank_pi] at h
  exact (Nat.not_succ_le_self n) h


theorem retain_sum (X : Finset Q)
    (test : ∀ v : List A, v.length ≤ Fintype.card Q - 1 →
      ∑ x ∈ X, f (run δ v x) = 0) (v : List A) :
    ∑ x ∈ X, f (run δ v x) = 0 := by
  suffices ∀ g ∈ cols δ f (Fintype.card Q - 1), ∑ x ∈ X, g x = 0
      from this _ (complete f δ v)
  intro g h
  unfold cols at h
  induction h using Submodule.span_induction with
  | mem y t =>
    obtain ⟨w,k,rfl⟩ := t
    exact test w k
  | zero => simp
  | add a b _ _ u v => simp only [Pi.add_apply,sum_add_distrib,u,v,add_zero]
  | smul c a _ u =>
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,u,mul_zero]

variable [DecidableEq Q] {𝒞 : Finset Q → Prop} {W B X : Finset Q}
    {a b x y : Q} {p q w u v : List A} {j h k L M U r m : ℕ}

/-- No assumption of strong connectivity, synchronization or attainable
minimum rank. A long avoiding word supplies a nonzero comparison. -/
theorem short_miss (avoid : ∃ w : List A, Disjoint B (out δ (w ++ q)))
    (one : ∀ u : List A, u.length ≤ Fintype.card Q - 1 →
      (X.filter fun x ↦ run δ (u ++ q) x ∈ B).card ≤ 1) :
    ∃ u : List A, u.length ≤ Fintype.card Q - 1 ∧ Disjoint B (go δ X (u ++ q)) := by
  by_contra! bad
  have hit (u : List A) (l : u.length ≤ Fintype.card Q - 1) :
      (X.filter fun x ↦ run δ (u ++ q) x ∈ B).card = 1 := by
    obtain ⟨y, ib, ig⟩ := not_disjoint_iff.mp (bad u l)
    obtain ⟨x, ix, rfl⟩ := mem_go.mp ig
    exact (one u l).antisymm (card_pos.mpr ⟨x, mem_filter.mpr ⟨ix, ib⟩⟩)
  let f : Q → ℝ := fun x ↦ (if run δ q x ∈ B then (X.card : ℝ) else 0) - 1
  have calc_sum (u : List A) :
      (∑ x ∈ X, f (run δ u x)) =
      ((X.filter fun x ↦ run δ (u ++ q) x ∈ B).card : ℝ)*X.card - X.card := by
    simp only [f, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      run_cat, Function.comp_apply, mul_one]
  have z (u : List A) (l : u.length ≤ Fintype.card Q - 1) :
      (∑ x ∈ X, f (run δ u x)) = 0 := by rw [calc_sum, hit u l]; simp
  obtain ⟨w, aw⟩ := avoid
  have no : (X.filter fun x ↦ run δ (w ++ q) x ∈ B) = ∅ := by
    exact eq_empty_of_forall_notMem fun x ix ↦ disjoint_left.mp aw (mem_filter.mp ix).2
      (in_range.mpr ⟨x, rfl⟩)
  have po : 0 < X.card := by
    have e := hit [] (Nat.zero_le _)
    exact lt_of_lt_of_le (by rw [e]; decide) (card_filter_le _ _)
  have t := retain_sum X z w
  rw [calc_sum, no, card_empty] at t
  have g : 0 < (X.card : ℝ) := by exact_mod_cast po
  rw [Nat.cast_zero, zero_mul, zero_sub] at t
  exact g.ne' (neg_eq_zero.mp t)

/-- A set with no short pair meeting may take a genuine path past an
entire test at once. The comparison may be a word of arbitrary length. -/
theorem miss_block (avoid : ∃ w : List A, Disjoint B (out δ (w ++ q)))
    (coal : ∀ x ∈ B, ∀ y ∈ B, run δ p x = run δ p y)
    (safe : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ v : List A,
      v.length ≤ (Fintype.card Q-1) + q.length + p.length → run δ v x ≠ run δ v y) :
    ∃ u : List A, u.length ≤ Fintype.card Q - 1 ∧ Disjoint B (go δ X (u ++ q)) := by
  apply short_miss avoid
  intro u ul
  apply card_le_one.mpr
  intro x ix y iy
  obtain ⟨x₁,x₂⟩ := mem_filter.mp ix
  obtain ⟨y₁,y₂⟩ := mem_filter.mp iy
  by_contra e
  exact safe x x₁ y y₁ e (u ++ q ++ p) (by simp only [List.length_append]; omega)
    (by rw [run_cat, Function.comp_apply, Function.comp_apply]; exact coal _ x₂ _ y₂)

#print axioms short_miss
#print axioms miss_block

end Cerny156.Rigid
