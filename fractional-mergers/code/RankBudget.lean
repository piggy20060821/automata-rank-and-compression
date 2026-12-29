/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import ExactExample

/-! # A sharp lower certificate for fractional coverage from a letter-rank budget -/

@[expose] public section

noncomputable section
namespace Cerny195.Limit

open Finset Cerny104 Cerny105 Cerny195.Play
open scoped Classical

variable {Q A : Type} [DecidableEq Q] [Fintype Q] {δ : A → Q → Q} {d k n q : ℕ}

/-- Losing at most d states on the whole set also bounds every restriction. -/
theorem lost_one (h : ∀ a, Fintype.card Q ≤ (out δ [a]).card + d) (S : Finset Q) (a : A) :
    S.card ≤ (go δ S [a]).card + d := by
  have sub := subset_univ S
  have l := card_union_le (S.image (δ a)) ((univ \ S).image (δ a))
  rw [← image_union, union_sdiff_of_subset sub] at l
  have r : ((univ \ S).image (δ a)).card ≤ (univ \ S).card := card_image_le
  rw [card_sdiff_of_subset sub,card_univ] at r
  have small := card_le_card sub
  rw [card_univ] at small
  have p := h a
  rw [out,go_one] at p
  rw [go_one]
  omega

theorem lost_word (h : ∀ a, Fintype.card Q ≤ (out δ [a]).card + d) (S : Finset Q) (u : List A) :
    S.card ≤ (go δ S u).card + d*u.length := by
  induction u generalizing S with
  | nil => simp
  | cons a u ih =>
    have a1 := lost_one h S a
    have a2 := ih (go δ S [a])
    rw [← go_append] at a2
    simp only [List.singleton_append] at a2
    rw [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem twice (m k : ℕ) :
    (m+1).choose (k+2) * ((k+2)*(k+1)) = (m+1)*m*((m-1).choose k) := by
  rw [← mul_assoc, ← Nat.add_one_mul_choose_eq m (k+1)]
  cases m with
  | zero => simp
  | succ r =>
    rw [mul_assoc, ← Nat.add_one_mul_choose_eq r k, Nat.succ_sub_one]
    ring

/-- The number of tests a single large fibre can serve per unit length is increasing. -/
theorem compare_yield (hk : 2 ≤ k) {j : ℕ} (hj : j ≤ q) :
    (d*j+1).choose k * q ≤ (d*q+1).choose k * j := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 2 r]
  have p : 0 < (r+2)*(r+1) := by positivity
  apply le_of_mul_le_mul_right _ p
  rw [mul_right_comm, mul_right_comm _ j, twice, twice]
  have L := Nat.mul_le_mul_left d hj
  have R := Nat.choose_le_choose r (Nat.sub_le_sub_right L 1)
  calc
    _ = ((d*j+1)*((d*j-1).choose r))*(d*j*q) := by ring
    _ ≤ ((d*q+1)*((d*q-1).choose r))*(d*j*q) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add_right L 1) R)
    _ = _ := by ring

/-- A certificate using only n, k, a rank-loss cap d and one breakpoint q. -/
theorem rank_budget (h : ∀ a, Fintype.card Q ≤ (out δ [a]).card + d)
    (s : Sync δ) (num : Fintype.card Q = n) (hk : 2 ≤ k) (kn : k ≤ n)
    {c : ℝ} (cn : 0 ≤ c) (cl : c ≤ (q:ℝ)+1)
    (ch : c*((d*q+1).choose k:ℝ) ≤ (q:ℝ)*(n.choose k:ℝ)) :
    c ≤ cost δ k := by
  obtain ⟨p,hp,eq⟩ := attained s k
  obtain ⟨i,_,pos,fee⟩ := hp.1.offer univ hk le_rfl (by rw [card_univ,num];omega)
  rw [card_univ,num] at pos fee
  rw [eq]
  let w := shortName δ i
  let b := bill p (shortName δ)
  let a := (n-(go δ univ w).card+1).choose k
  change 0 < a at pos
  change (w.length:ℝ) ≤ (a:ℝ) / (n.choose k:ℝ)*b at fee
  have pa : (0:ℝ) < a := by exact_mod_cast pos
  have pn : (0:ℝ) < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos kn
  have fee' : (w.length:ℝ)*(n.choose k:ℝ) ≤ (a:ℝ)*b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ pn] at fee
    exact fee
  suffices goal : (a:ℝ)*c ≤ (w.length:ℝ)*(n.choose k:ℝ) from
    le_of_mul_le_mul_left (goal.trans fee') pa
  by_cases few : w.length ≤ q
  · have loss := lost_word h univ w
    rw [card_univ,num] at loss
    have le : a ≤ (d*w.length+1).choose k :=
      Nat.choose_le_choose k (by omega)
    have wp : 0 < w.length := by
      by_contra! np
      rw [show w.length = 0 by omega,mul_zero,zero_add,Nat.choose_eq_zero_of_lt
        (by omega : 1 < k)] at le
      omega
    have qp : (0:ℝ) < q := by exact_mod_cast wp.trans_le few
    have scale : (a:ℝ)*q ≤ ((d*q+1).choose k:ℝ)*w.length := by
      exact_mod_cast (Nat.mul_le_mul_right q le).trans (compare_yield hk few)
    apply le_of_mul_le_mul_right _ qp
    calc
      _ = (a:ℝ)*q*c := by ring
      _ ≤ ((d*q+1).choose k:ℝ)*w.length*c := mul_le_mul_of_nonneg_right scale cn
      _ = c*((d*q+1).choose k:ℝ)*w.length := by ring
      _ ≤ (q:ℝ)*(n.choose k:ℝ)*w.length := mul_le_mul_of_nonneg_right ch (Nat.cast_nonneg _)
      _ = _ := by ring
  · have ne : (univ : Finset Q).Nonempty := card_pos.mp (by rw [card_univ,num];omega)
    have full : 0 < (go δ univ w).card := card_pos.mpr (ne.image _)
    have all : a ≤ n.choose k := Nat.choose_le_choose k (by omega)
    have len : (q:ℝ)+1 ≤ w.length := by exact_mod_cast (by omega : q+1 ≤ w.length)
    rw [mul_comm (w.length:ℝ)]
    exact mul_le_mul (by exact_mod_cast all) (cl.trans len) cn (Nat.cast_nonneg _)

theorem exact_divisible (h : ∀ a, Fintype.card Q ≤ (out δ [a]).card + d)
    (s : Sync δ) (num : Fintype.card Q = d*(q+1)+1) (hk : 2 ≤ k)
    (kn : k ≤ d*(q+1)+1) :
    (q:ℝ)+1 ≤ cost δ k := by
  apply rank_budget h s num hk kn (q:=q) (by positivity) le_rfl
  rw [mul_comm, mul_comm (q:ℝ)]
  exact_mod_cast compare_yield (d:=d) hk (Nat.le_succ q)

/-- Equal-weight coverage by words merging all blocks of a fixed size.
The word is allowed to depend on the block. -/
theorem block_cover (num : Fintype.card Q = n)
    {m : ℕ} (hk : 2 ≤ k) (km : k ≤ m) (mn : m ≤ n)
    (existsWord : ∀ X : Finset Q, X.card=m →
      ∃ u : List A, u.length ≤ q ∧ (go δ X u).card = 1) :
    cost δ k ≤ ((q:ℝ)*n.choose k)/(m.choose k:ℝ) := by
  classical
  have give (X : Finset Q) : ∃ u : List A, X.card=m →
      u.length ≤ q ∧ (go δ X u).card = 1 := by
    by_cases e : X.card=m
    · obtain ⟨u,h⟩ := existsWord X e
      exact ⟨u,fun _ ↦ h⟩
    exact ⟨[],fun eq ↦ (e eq).elim⟩
  choose W hW using give
  let B := (univ:Finset Q).powersetCard m
  let M : ℝ := (n-k).choose (m-k)
  have mp : 0 < M := by
    unfold M
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right mn k)
  let p (X : Finset Q) := if X ∈ B then M⁻¹ else (0:ℝ)
  have hp (X) : 0 ≤ p X := by
    unfold p
    split <;> positivity
  have cover : Joint δ k p W := by
    apply (exact_size hk (kn:=by omega)).mpr
    refine ⟨hp,?_⟩
    intro S hs
    let D := (univ \ S).powersetCard (m-k)
    let Y (R : Finset Q) := S ∪ R
    have ds (R) (r : R ∈ D) : Disjoint S R := by
      apply disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp ((mem_powersetCard.mp r).1 hy)).2 hx
    have ym (R) (r : R ∈ D) : (Y R).card = m := by
      unfold Y
      rw [card_union_of_disjoint (ds R r),hs,(mem_powersetCard.mp r).2]
      omega
    have re (R) (r : R ∈ D) : Y R \ S = R := by
      ext x
      simp only [Y,mem_sdiff,mem_union]
      have n : x ∈ R → x ∉ S := fun a b ↦ disjoint_left.mp (ds R r) b a
      tauto
    have inj : Set.InjOn Y ↑D := by
      intro R r T t z
      rw [← re R r, z, re T t]
    let f (X : Finset Q) := p X * (if (go δ S (W X)).card=1 then 1 else 0)
    have ff (R) (r : R ∈ D) : f (Y R) = M⁻¹ := by
      have low := card_le_card (go_mono δ (show S ⊆ Y R from subset_union_left) (W (Y R)))
      rw [(hW (Y R) (ym R r)).2] at low
      have ne : S.Nonempty := card_pos.mp (by omega)
      have pos : 0 < (go δ S (W (Y R))).card := card_pos.mpr (ne.image _)
      have hit : Y R ∈ B := mem_powersetCard.mpr ⟨subset_univ _, ym R r⟩
      simp [f,p,hit,show (go δ S (W (Y R))).card=1 by omega]
    calc
      (1:ℝ) = ∑ _R ∈ D, M⁻¹ := by
        rw [sum_const,nsmul_eq_mul]
        have card : (D.card:ℝ) = M := by
          unfold D M
          rw [card_powersetCard,card_sdiff_of_subset (subset_univ S),card_univ,num,hs]
        rw [card,mul_inv_cancel₀ mp.ne']
      _ = ∑ X ∈ D.image Y, f X := by
        rw [sum_image inj]
        exact sum_congr rfl fun R r ↦ (ff R r).symm
      _ ≤ ∑ X, f X := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro X _ _
        unfold f
        exact mul_nonneg (hp _) (by split <;> simp)
  refine (cost_le (feasible cover)).trans ?_
  have mk : 0 < (m.choose k:ℝ) := by exact_mod_cast Nat.choose_pos km
  have eq : (n.choose m:ℝ) * m.choose k = (n.choose k:ℝ)*M := by
    unfold M
    exact_mod_cast Nat.choose_mul (n:=n) km
  calc
    bill p W = ∑ X ∈ B, M⁻¹ * ((W X).length:ℝ) := by
      simp only [bill,p,ite_mul,zero_mul,sum_ite_mem,univ_inter]
    _ ≤ ∑ _X ∈ B, M⁻¹ * (q:ℝ) :=
      sum_le_sum fun X h ↦ mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hW X (mem_powersetCard.mp h).2).1) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,show B.card=n.choose m by
        unfold B;rw [card_powersetCard,card_univ,num] ,eq_div_iff mk.ne']
      calc
        _ = (q:ℝ)*((n.choose m:ℝ)*m.choose k)*M⁻¹ := by ring
        _ = _ := by rw [eq,← mul_assoc, mul_assoc _ M, mul_inv_cancel₀ mp.ne',mul_one]

/-- If a word reaches the elementary rank bound and d divides n-1,
the fractional optimum equals the shortest length, for every test size. -/
theorem exact_reset (h : ∀ a, Fintype.card Q ≤ (out δ [a]).card + d)
    (num : Fintype.card Q = d*(q+1)+1) (hk : 2 ≤ k) (kn : k ≤ d*(q+1)+1)
    {w : List A} (reset : (out δ w).card=1) (len : w.length ≤ q+1) :
    cost δ k = (q:ℝ)+1 ∧ shortest δ = q+1 := by
  have s : Sync δ := ⟨w,reset⟩
  have lo := exact_divisible h s num hk kn
  have mid := cost_le (s.feasible k)
  have up := (shortest_le reset).trans len
  exact ⟨le_antisymm (mid.trans (by exact_mod_cast up)) lo,
    up.antisymm (by exact_mod_cast lo.trans mid)⟩


/-- A matching upper construction when every block of size 1+dq can be
merged in q letters. There is no division when that size is below k. -/
theorem exact_blocks (h : ∀ a, Fintype.card Q ≤ (out δ [a]).card + d)
    (num : Fintype.card Q = n) (hk : 2 ≤ k) (kn : k ≤ n)
    (mn : d*q+1 ≤ n) (allBlocks : ∀ X : Finset Q, X.card = d*q+1 →
      ∃ u : List A, u.length ≤ q ∧ (go δ X u).card = 1)
    {w : List A} (reset : (out δ w).card=1) (len : w.length ≤ q+1) :
    cost δ k = if k ≤ d*q+1 then
      min ((q:ℝ)+1) ((q:ℝ)*n.choose k/((d*q+1).choose k:ℝ))
      else (q:ℝ)+1 := by
  have s : Sync δ := ⟨w,reset⟩
  have up : cost δ k ≤ (q:ℝ)+1 :=
    (cost_le (s.feasible k)).trans (by exact_mod_cast (shortest_le reset).trans len)
  split
  next km =>
    refine le_antisymm (le_min up (block_cover num hk km mn allBlocks)) ?_
    have mp : 0 < ((d*q+1).choose k:ℝ) := by exact_mod_cast Nat.choose_pos km
    apply rank_budget h s num hk kn (q:=q) (by positivity) (min_le_left ..)
    exact (le_div_iff₀ mp).mp (min_le_right ..)
  next km =>
    refine up.antisymm (rank_budget h s num hk kn (q:=q) (by positivity) le_rfl ?_)
    rw [Nat.choose_eq_zero_of_lt (by omega : d*q+1 < k),Nat.cast_zero,mul_zero]
    positivity

#print axioms exact_blocks

#print axioms rank_budget
#print axioms block_cover
#print axioms exact_reset
end Cerny195.Limit
