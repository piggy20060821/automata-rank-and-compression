/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ActiveTests193

/-!
# Selecting many disjoint inverse tests
-/

@[expose] public section

noncomputable section

namespace Cerny193.Activity

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny150
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F : Finset Q} {u v w : List A}
    {n m k j t H L B J K T G N C : ℕ}
    {I : Type*} {P R Z : Finset I} {p : I → ℝ} {W : I → List A} {M : I → Finset Q}


omit [Fintype Q] in
/-- A maximal disjoint subfamily hits every nonempty member. -/
theorem cover (nonempty : ∀ i ∈ R, (M i).Nonempty) :
    ∃ P ⊆ R, (P : Set I).PairwiseDisjoint M ∧
      ∀ i ∈ R, ∃ x ∈ P.biUnion M, x ∈ M i := by
  let 𝓕 := R.powerset.filter fun (J : Finset I) ↦ (J : Set I).PairwiseDisjoint M
  have zero : ∅ ∈ 𝓕 := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Set.PairwiseDisjoint]⟩
  obtain ⟨P,hp,mx⟩ := exists_max_image 𝓕 card ⟨∅,zero⟩
  obtain ⟨sub,pair⟩ := mem_filter.mp hp
  rw [mem_powerset] at sub
  refine ⟨P,sub,pair,fun i hi ↦ ?_⟩
  by_cases old : i ∈ P
  · obtain ⟨x,hx⟩ := nonempty i hi
    exact ⟨x,mem_biUnion.mpr ⟨i,old,hx⟩,hx⟩
  by_contra! miss
  have grow : insert i P ∈ 𝓕 := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi sub),?_⟩
    rw [coe_insert,Set.pairwiseDisjoint_insert]
    refine ⟨pair,fun j hj _ ↦ disjoint_left.mpr fun x hxi hxj ↦ ?_⟩
    exact miss x (mem_biUnion.mpr ⟨j,hj,hxj⟩) hxi
  have := mx _ grow
  rw [card_insert_of_notMem old] at this
  omega

variable [Fintype I]

/-- The input law controls the incidence of the covering set from above. -/
theorem many (pt : 0 < T) (size : F.card = k)
    (law : Law p) (even : EvenTest δ F W p T)
    (mass : (1:ℝ) ≤ 4*∑ i ∈ R, p i)
    (hit : ∀ i ∈ R, ∃ x ∈ X, x ∈ inv δ F (W i)) (small : X.card ≤ m*k) :
    Fintype.card Q ≤ 8*k^2*m := by
  have h (i : I) (hi : i ∈ R) : 1 ≤ sample δ F X [] W i := by
    obtain ⟨x,hx,xw⟩ := hit i hi
    have hz : 0 < (sources δ X (W i) F).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,Cerny149.mem_inv.mp xw⟩⟩
    unfold sample
    rw [List.nil_append]
    exact_mod_cast hz
  have lower : ∑ i ∈ R, p i ≤ avg p (sample δ F X [] W) := by
    refine (sum_le_sum (s:=R) (f:=p) (g:=fun i ↦ p i * sample δ F X [] W i)
      (fun i hi ↦ le_mul_of_one_le_right (law.1 i) (h i hi))).trans ?_
    exact sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (law.1 i) (Nat.cast_nonneg _)
  have low : (1:ℝ) ≤ 4*avg p (sample δ F X [] W) :=
    mass.trans (mul_le_mul_of_nonneg_left lower (by norm_num))
  have up := even.upper X []
  rw [size] at up
  have sm : (X.card:ℝ) ≤ (m:ℝ)*k := by exact_mod_cast small
  have tt : (T:ℝ)+1 ≤ 2*T := by
    have p' : (1:ℝ) ≤ T := by exact_mod_cast pt
    linarith
  have lt : (Fintype.card Q:ℝ) ≤ 8*(k:ℝ)^2*m := by
    apply le_of_mul_le_mul_left _ (show 0 < (T:ℝ) by positivity)
    have high := mul_le_mul_of_nonneg_right
      (mul_le_mul sm tt (by positivity) (by positivity)) (show 0 ≤ (k:ℝ) by positivity)
    linarith only [up, high, mul_le_mul_of_nonneg_left low
      (show 0 ≤ (Fintype.card Q:ℝ)*T by positivity)]
  exact_mod_cast lt


/-- If the target has not shrunk, a fixed disjoint family keeps all its
counts above the baseline and has uniformly bounded *integer* score. -/
theorem prepare (pn : 0 < Fintype.card Q) (pk : 0 < k) (size : F.card = k)
    (room : 8*G ≤ Fintype.card Q) (toll : Fintype.card Q*k ≤ T*G)
    (first : HasLaw δ F T B)
    (safe : ∀ u : List A, u.length ≤ B+L → k ≤ (inv δ F u).card) :
    ∃ (I : Type uQ) (M : I → Finset Q) (P : Finset I),
      (P : Set I).PairwiseDisjoint M ∧ Fintype.card Q ≤ 8*k^2*P.card ∧
      ∀ u : List A, u.length ≤ L →
        (∀ i, k ≤ (inv δ (M i) u).card) ∧ score δ k M P u ≤ 4*G := by
  obtain ⟨I,inst,W,p,num,law,short,even⟩ := first
  have pt : 0 < T := Nat.pos_of_ne_zero fun z ↦ by
    rw [z,zero_mul] at toll
    exact (Nat.mul_pos pn pk).not_ge toll
  let M := fun i ↦ inv δ F (W i)
  have all (u : List A) (hu : u.length ≤ L) (i) :
      k ≤ (inv δ F (u++W i)).card := by
    apply safe
    rw [List.length_append]
    have := short i
    omega
  have bound (u : List A) (hu : u.length ≤ L) :
      (Fintype.card Q:ℝ) * avg p (fun i ↦ (extra δ k M u i:ℝ)) ≤ G :=
    upper_extra pn pt size toll law even (all u hu)
  let R := univ.filter (fun i ↦ 1 ≤ (2:ℝ)*(Fintype.card Q+1)*p i ∧ extra δ k M [] i = 0)
  have mass : (1:ℝ) ≤ 4*∑ i ∈ R, p i :=
    retained_mass pn room num law (bound [] (by simp)) fun i hi ei ↦
      mem_filter.mpr ⟨mem_univ _,hi,ei⟩
  have eq (i : I) (hi : i ∈ R) : (M i).card = k := by
    have z := (mem_filter.mp hi).2.2
    have lo := all [] (by simp) i
    rw [List.nil_append] at lo
    rw [extra,inv_nil] at z
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp z) lo
  obtain ⟨P,sub,pair,hit⟩ := cover (M:=M) (R:=R)
    fun i hi ↦ card_pos.mp (by rw [eq i hi]; exact pk)
  have small := card_biUnion_le_card_mul P M k fun i hi ↦ (eq i (sub hi)).le
  refine ⟨I,M,P,pair,many pt size law even mass hit small,fun u hu ↦ ⟨fun i ↦ ?_,?_⟩⟩
  · rw [show M i = inv δ F (W i) from rfl,← inv_cat]
    exact all u hu i
  · exact retained_bound pn law (fun i hi ↦ (mem_filter.mp (sub hi)).2.1) (bound u hu)

end Cerny193.Activity
