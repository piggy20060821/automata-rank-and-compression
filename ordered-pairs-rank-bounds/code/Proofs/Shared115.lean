/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Star115

/-!
# One clock for every short translate of a low-rank image
-/

@[expose] public section

noncomputable section

namespace Cerny115

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q]

structure Reserve (δ : A → Q → Q) [Fintype Q] (v : List A) (e : ℕ) : Prop where
  sc : TransitiveAction δ
  rank : ∀ w : List A, w.length ≤ 3*v.length + 4*Fintype.card Q →
    (out δ v).card ≤ (out δ w).card + e



theorem reserve_word (sc : TransitiveAction δ) (pos : 0 < Fintype.card Q)
    (enough : Fintype.card Q ≤ j*(e+1)) :
    ∃ v : List A, v.length ≤ 7^j*Fintype.card Q ∧ Reserve δ v e := by
  by_contra bad
  have more (i : ℕ) (le : i ≤ j) : ∃ v : List A, v.length ≤ 7^i*Fintype.card Q ∧
      (out δ v).card + i*(e+1) ≤ Fintype.card Q := by
    induction i with
    | zero => exact ⟨[],by simp,by simp [out]⟩
    | succ i ih =>
      obtain ⟨v,cost,old⟩ := ih (by omega)
      have early := Nat.mul_le_mul_right (Fintype.card Q)
        (Nat.pow_le_pow_right (n:=7) (by decide) (show i ≤ j by omega))
      have no : ¬∀ w : List A, w.length ≤ 3*v.length+4*Fintype.card Q →
          (out δ v).card ≤ (out δ w).card + e :=
        fun h ↦ bad ⟨v,cost.trans early,sc,h⟩
      push Not at no
      obtain ⟨w,price,gain⟩ := no
      have one : Fintype.card Q ≤ 7^i*Fintype.card Q :=
        Nat.le_mul_of_pos_left _ (by positivity)
      refine ⟨w,?_,by rw [Nat.succ_mul]; omega⟩
      rw [pow_succ,mul_comm (7^i),mul_assoc]
      omega
  obtain ⟨w,_,d⟩ := more j le_rfl
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  have nz : 0 < (out δ w).card := card_pos.mpr ⟨_,run_mem (mem_univ x) ..⟩
  omega


def window (Q : Type*) [Fintype Q] (v : List A) := 3*v.length + 5*Fintype.card Q

/-- This test looks at one fixed image only. -/
def Steady (δ : A → Q → Q) (v : List A) (e t : ℕ) :=
  window Q v ≤ t ∧ peak δ (out δ v) (t+Fintype.card Q) ≤
    peak δ (out δ v) (t-window Q v+Fintype.card Q) + e

instance (δ : A → Q → Q) (v : List A) (e t : ℕ) : Decidable (Steady δ v e t) := by
  unfold Steady
  infer_instance

private theorem moving_sum (f : ℕ → ℕ) (bound : ∀ i, f i ≤ n) (B L : ℕ) :
    (∑ t ∈ range L, f t) ≤ (∑ t ∈ range L, f (t-B)) + B*n := by
  have equal : (∑ i ∈ range L, f i) = ∑ i ∈ range L, f (B+i-B) := by simp
  have inc : (∑ t ∈ range L, f t) ≤ ∑ t ∈ range (L+B), f (t-B) := by
    rw [Nat.add_comm L B,sum_range_add,equal]
    exact Nat.le_add_left _ _
  rw [sum_range_add] at inc
  have last : (∑ i ∈ range B, f (L+i-B)) ≤ B*n := by
    simpa using sum_le_card_nsmul (range B) (fun i ↦ f (L+i-B)) n (fun i _ ↦ bound _)
  omega

theorem exceptions (δ : A → Q → Q) (v : List A)
    (enough : Fintype.card Q ≤ j*(e+1)) (L : ℕ) :
    ((range L).filter fun t ↦ ¬Steady δ v e t).card ≤ window Q v * (j+1) := by
  let B := window Q v
  let f := fun i ↦ peak δ (out δ v) (i+Fintype.card Q)
  let H := (range L).filter fun t ↦ f (t-B) + e < f t
  have cap (t : ℕ) : f t ≤ Fintype.card Q := (peak_cap ..).trans (card_le_univ _)
  have delta : H.card*(e+1) + (∑ t ∈ range L, f (t-B)) ≤ ∑ t ∈ range L, f t := by
    have eq : H.card * (e+1) = ∑ _ ∈ H, (e+1) := by simp
    rw [eq]
    unfold H
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro t _
    split
    · omega
    simpa using peak_mono δ (out δ v) (Nat.add_le_add_right (Nat.sub_le t B) (Fintype.card Q))
  have capH : H.card ≤ B*j := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<e+1 by omega)
    have hz := Nat.mul_le_mul_left B enough
    rw [← mul_assoc] at hz
    have := moving_sum f cap B L
    omega
  have incl : ((range L).filter fun t ↦ ¬Steady δ v e t) ⊆ H ∪ range B := by
    intro t mt
    obtain ⟨m,no⟩ := mem_filter.mp mt
    by_cases b : B ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨m,lt_of_not_ge fun g ↦ no ⟨b,g⟩⟩)
    exact mem_union_right _ (mem_range.mpr (by omega))
  have z := (card_le_card incl).trans (card_union_le ..)
  rw [card_range] at z
  change _ ≤ B*(j+1)
  rw [Nat.mul_succ]
  omega


theorem Reserve.shrink (P : Reserve δ v e) :
    Stable δ v e := ⟨P.sc,fun w c ↦ P.rank _ (by omega)⟩

theorem translated (δ : A → Q → Q) (v u : List A) :
    (out δ (v++u)).card ≤ (out δ v).card := by
  rw [out_append]
  exact go_le ..

theorem Reserve.shift (P : Reserve δ v e) (cost : u.length ≤ Fintype.card Q) :
    Stable δ (v++u) (2*e) := by
  refine ⟨P.sc,fun w c ↦ ?_⟩
  rw [List.length_append] at c
  have z := P.rank w (by omega)
  exact (translated δ v u).trans (by omega)

theorem translate_peak (δ : A → Q → Q) (v : List A) (t : ℕ)
    (cost : u.length ≤ Fintype.card Q) :
    peak δ (out δ (v++u)) t ≤ peak δ (out δ v) (t+Fintype.card Q) := by
  rw [out_append]
  apply Finset.sup_le
  intro z mz
  obtain ⟨x,hx,rfl⟩ := mem_go.mp mz
  apply le_trans _ (card_near hx δ _)
  apply card_le_card_of_surjOn (run δ u)
  intro r mr
  obtain ⟨a,c⟩ := mem_near.mp mr
  obtain ⟨y,hy,rfl⟩ := mem_go.mp a
  exact ⟨y,mem_near.mpr ⟨hy,c.before (by omega)⟩,rfl⟩

/-- Any center in a short translate can be sent to a maximizer of the old
peak. An additive error is paid for the points not hit on return. -/
theorem Reserve.back (P : Reserve δ v e) (cost : u.length ≤ Fintype.card Q)
    (mx : x ∈ out δ (v++u)) (lag : v.length + Fintype.card Q + s ≤ t) :
    peak δ (out δ v) s ≤ peak δ (out δ (v++u)) t + e := by
  apply Finset.sup_le
  intro z mz
  obtain ⟨p,_,eq⟩ := mem_go.mp mz
  obtain ⟨a,da,xa⟩ := P.sc.short x p
  let W := a++v
  let Z := out δ (v++u)
  let U := go δ Z W
  let H := near δ (out δ v) s z
  have cheap : W.length+s ≤ t := by
    unfold W
    rw [List.length_append]
    omega
  have aim : run δ W x = z := by simp only [W,run_cat,Function.comp_apply,xa,eq]
  have high : (out δ v).card ≤ U.card + e := by
    unfold U Z
    rw [← out_append]
    exact P.rank _ (by simp only [W,List.length_append]; omega)
  have inside : U ⊆ out δ v := by
    unfold U W
    rw [go_append]
    exact go_sub ..
  have small := card_le_card (union_subset (near_sub δ (out δ v) s z) inside)
  have image : (H ∩ U).card ≤ (near δ Z t x).card := by
    apply card_le_card_of_surjOn (run δ W)
    intro y my
    obtain ⟨h,g⟩ := mem_inter.mp my
    obtain ⟨q,mq,rfl⟩ := mem_go.mp g
    have d := (mem_near.mp h).2
    rw [← aim] at d
    exact ⟨q,mem_near.mpr ⟨mq,d.before cheap⟩,rfl⟩
  have paid := image.trans (card_near mx δ t)
  have glue := card_inter_add_card_union H U
  change (H ∪ U).card ≤ _ at small
  change H.card ≤ _
  omega

theorem Reserve.common (P : Reserve δ v e) (cost : u.length ≤ Fintype.card Q)
    (mx : x ∈ out δ (v++u)) (steady : Steady δ v e t) : Calm δ (v++u) (2*e) t := by
  obtain ⟨c,g⟩ := steady
  refine ⟨by simp only [Cerny114.width,List.length_append]; unfold window at c; omega,?_⟩
  have q := P.back (s:=t-window Q v+Fintype.card Q) (t:=t-Cerny114.width Q (v++u)) cost mx
    (by simp only [window,Cerny114.width,List.length_append]; unfold window at c; omega)
  have h := translate_peak δ v t cost
  omega

theorem Reserve.center (P : Reserve δ v e) (x : Q) :
    ∃ u : List A, u.length ≤ Fintype.card Q ∧ x ∈ out δ (v++u) := by
  obtain ⟨u,d,g⟩ := P.sc.short (run δ v x) x
  refine ⟨u,by omega,?_⟩
  rw [out_append]
  exact mem_go.mpr ⟨_,run_mem (mem_univ _) ..,g⟩

theorem Reserve.omit_count (P : Reserve δ v e) (cost : u.length ≤ Fintype.card Q) :
    (singles δ v \ out δ (v++u)).card ≤ e ∧
    (univ \ out δ (v++u)).card ≤ Fintype.card Q - (out δ v).card + e := by
  have floor := P.rank (v++u++v) (by simp only [List.length_append]; omega)
  rw [out_append] at floor
  have single := missing_sources δ v (out δ (v++u))
  have size := go_le δ (out δ (v++u)) v
  have rest := card_sdiff_add_card_eq_card (subset_univ (out δ (v++u)))
  rw [card_univ] at rest
  omega
#print axioms Reserve.common

end Cerny115
