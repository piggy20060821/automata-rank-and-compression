/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectPressure155

/-!
# A constant positive reading on a proper set cannot last for n layers

Use the pullback-span argument of Space151 with an arbitrary centred column.
This version starts at dimension one for each nonzero column.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104 Module
open scoped Classical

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

private theorem zero_read (r : Q → ℕ)
    (test : ∀ v : List A, v.length ≤ Fintype.card Q - 1 →
      ∑ x, (r x : ℝ)*f (run δ v x) = 0) (v : List A) :
    ∑ x, (r x : ℝ)*f (run δ v x) = 0 := by
  suffices ∀ g ∈ cols δ f (Fintype.card Q - 1), ∑ x, (r x : ℝ)*g x = 0
      from this _ (complete f δ v)
  intro g h
  unfold cols at h
  induction h using Submodule.span_induction with
  | mem y t =>
    obtain ⟨w,k,rfl⟩ := t
    exact test w k
  | zero => simp
  | add a b _ _ u v => simp only [Pi.add_apply,mul_add,sum_add_distrib,u,v,add_zero]
  | smul c a _ u =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,
      ← mul_sum,u,mul_zero]

variable [DecidableEq Q] {C : Finset Q} {r : Q → ℕ} {k : ℕ}

private theorem evaluate (r : Q → ℕ) (C : Finset Q) (δ : A → Q → Q)
    (v : List A) (k : ℕ) :
    (∑ x, (r x : ℝ)*((if run δ v x ∈ C then (total r : ℝ) else 0) - k)) =
      ((∑ y ∈ C, send δ v r y : ℕ) : ℝ) * total r - (total r : ℝ)*k := by
  have i : ∑ y ∈ C, send δ v r y = ∑ x : Q with run δ v x ∈ C, r x := by
    rw [← sum_fiberwise_of_maps_to
      (g:=run δ v) (t:=C) (s:=univ.filter (fun x ↦ run δ v x ∈ C))
      (fun _ h ↦ (mem_filter.mp h).2) r]
    apply sum_congr rfl
    intro z hz
    unfold send
    rw [filter_filter]
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun a ↦ ⟨a.1,a.2 ▸ hz,a.2⟩,fun a ↦ ⟨a.1,a.2.2⟩⟩
  rw [i]
  simp only [mul_sub,sum_sub_distrib,mul_ite,mul_zero,Nat.cast_sum,← sum_mul,← sum_filter]
  simp [total,Nat.cast_sum]

/-- A uniform reading on all short shifts persists under all words. The last
sentence is used by choosing a reset followed by a route outside the test. -/
theorem impossible (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ w : List A, ∀ x y, run δ w x = run δ w y)
    (proper : C.card < Fintype.card Q) (pos : 0 < k) (mass : 0 < total r)
    (test : ∀ v : List A, v.length ≤ Fintype.card Q - 1 →
      ∑ y ∈ C, send δ v r y = k) : False := by
  have ne : ∃ x, x ∉ C := by
    by_contra! full
    have t := card_le_card (show univ ⊆ C from fun x _ ↦ full x)
    rw [card_univ] at t
    omega
  obtain ⟨x,h⟩ := ne
  obtain ⟨w,wc⟩ := reset
  obtain ⟨u,t⟩ := sc (run δ w x) x
  let f (z : Q) : ℝ := (if z ∈ C then (total r : ℝ) else 0) - k
  have a : ∀ v : List A, v.length ≤ Fintype.card Q - 1 →
      ∑ z, (r z : ℝ)*f (run δ v z) = 0 := by
    intro v b
    unfold f
    rw [evaluate,test v b,mul_comm,sub_self]
  have z := zero_read r a (w ++ u)
  have e (y : Q) : run δ (w ++ u) y = x := by
    rw [run_cat,Function.comp_apply,wc y x,t]
  have empty : ∑ y ∈ C, send δ (w ++ u) r y = 0 := by
    apply sum_eq_zero
    intro y m
    apply sum_eq_zero
    intro q l
    exact (h ((e q).symm.trans (mem_filter.mp l).2 ▸ m)).elim
  unfold f at z
  rw [evaluate,empty,Nat.cast_zero,zero_mul,zero_sub,neg_eq_zero] at z
  have v : (0 : ℝ) < (total r : ℝ)*k := by positivity
  exact v.ne' z

#print axioms impossible

end Cerny155.Redirect
