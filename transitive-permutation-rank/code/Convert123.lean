/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Separation123
public import Payment110

/-!
# Turning the continuous objective into a physical word at any attainable target rank
-/

@[expose] public section

noncomputable section

namespace Cerny123

open Finset Cerny104 Cerny105

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t : ℝ}

open Cerny110

theorem one_output (δ : A → Q → Q) (u : List A) (x : Q) :
    reward (act δ u (1 : Q → ℝ) x) = if x ∈ out δ u then 1 else 0 := by
  split
  next m =>
    obtain ⟨y,_,e⟩ := mem_go.mp m
    apply reward_high
    rw [act_apply]
    apply le_trans _ (single_le_sum (f:=fun z ↦ if run δ u z = x then (1:ℝ) else 0)
      ?_ (mem_univ y))
    · simp [e]
    intro z _
    split <;> norm_num
  next l =>
    rw [absent δ _ (show x ∉ go δ univ u from l),reward_zero]

theorem count_output (δ : A → Q → Q) (u : List A) :
    (∑ x ∈ mobile δ u, reward (act δ u (1 : Q → ℝ) x)) =
      ((mobile δ u ∩ out δ u).card : ℝ) := by
  simp only [one_output,sum_boole,filter_mem_eq_inter]

theorem need (δ : A → Q → Q) (u v : List A) :
    (out δ u).card - (out δ v).card ≤ (mobile δ u ∩ out δ u).card := by
  have q : (out δ u) ⊆ (mobile δ u ∩ out δ u) ∪ out δ (v++u) := by
    intro x m
    by_cases j : x ∈ out δ (v++u)
    · exact mem_union_right _ j
    exact mem_union_left _ (mem_inter.mpr ⟨mem_mobile.mpr ⟨v,j⟩,m⟩)
  have y := (card_le_card q).trans (card_union_le _ _)
  have d : (out δ (v++u)).card ≤ (out δ v).card := by
    unfold out
    rw [go_append]
    exact go_le ..
  omega

theorem continue_rank (δ : A → Q → Q) (u v : List A) :
    ∃ w, (out δ w).card ≤ (out δ v).card ∧
      w.length ≤ u.length + (mobile δ u ∩ out δ u).card * (Fintype.card Q).choose 2 := by
  let r := (out δ v).card
  let B := (Fintype.card Q).choose 2
  have h : ∀ X : Finset Q, r < X.card → ∃ y, List.length y ≤ B ∧ (go δ X y).card < X.card := by
    intro X l
    unfold B
    rw [Nat.choose_two_right]
    exact cheap (possible_drop (r:=r) ⟨v,le_rfl⟩ l)
  obtain ⟨z,p,l⟩ := two_parts (r:=r) (k:=0) (L:=B) (U:=B)
    (fun X t ↦ h X (by simpa using t)) (fun X t _ ↦ h X t) (out δ u)
  simp only [payment,max_eq_left (Nat.zero_le _),min_eq_right (Nat.zero_le _),
    Nat.zero_sub,zero_mul,add_zero] at p
  refine ⟨u++z,?_,?_⟩
  · simpa only [r,out,go_append] using l
  rw [List.length_append]
  exact Nat.add_le_add_left (p.trans (Nat.mul_le_mul_right B (need δ u v))) _

theorem score_one (δ : A → Q → Q) (k c : ℝ) (u : List A) :
    score δ k c (1 : Q → ℝ) u = k*u.length +
      (mobile δ u ∩ out δ u).card - 2*c*Fintype.card Q := by
  simp [score,count_output,mass]

theorem Peak.word (P : Peak δ k c f t) (k0 : 0 ≤ k)
    (unit : k * ((Fintype.card Q).choose 2 : ℕ) ≤ 1) (v : List A) :
    ∃ w, (out δ w).card ≤ (out δ v).card ∧
      k*w.length ≤ 2*(1-c)*mass f + 2*c*Fintype.card Q := by
  obtain ⟨u,l⟩ := P.high 1 (fun _ ↦ zero_le_one)
  rw [score_one] at l
  obtain ⟨w,r,d⟩ := continue_rank δ u v
  refine ⟨w,r,?_⟩
  have e := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr d) k0
  rw [Nat.cast_add,Nat.cast_mul] at e
  have z := (P.low []).trans (score_nil P.nn δ k c)
  have a := mul_le_mul_of_nonneg_right unit
    (Nat.cast_nonneg (α:=ℝ) (mobile δ u ∩ out δ u).card)
  linarith

theorem Peak.rank (P : Peak δ k c f t) (k0 : 0 ≤ k)
    (unit : k * ((Fintype.card Q).choose 2 : ℕ) ≤ 1) (cl : c ≤ 1) (cp : 0 ≤ c)
    (D : Separated δ f h) (h0 : 0 ≤ h) (v : List A) :
    ∃ w, (out δ w).card ≤ (out δ v).card ∧
      2*h^2*c * (k*w.length) ≤ 1-c + 4*h^2*c^2*Fintype.card Q := by
  obtain ⟨w,r,b⟩ := P.word k0 unit v
  refine ⟨w,r,?_⟩
  have a := mul_le_mul_of_nonneg_left ((P.separated k0 D h0).trans unit)
    (sub_nonneg.mpr cl)
  have u := mul_le_mul_of_nonneg_left b (show 0 ≤ 2*h^2*c by positivity)
  linarith

#print axioms Peak.rank

end Cerny123
