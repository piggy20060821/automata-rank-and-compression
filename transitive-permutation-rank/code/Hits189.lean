/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Transmit189

/-!
# A uniform bound on visits to the same exceptional physical set
-/

@[expose] public section

noncomputable section

namespace Cerny189.Follow

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny188.Charts Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}


variable {T : Finset (List A × Q)}

def visit (δ : A → Q → Q) (z : List A) (T : Finset (List A × Q))
    (R : Finset Q) (t : List A) := R.filter fun x ↦ hit δ z T (run δ t x)

omit [Fintype Q] [DecidableEq A] in
theorem few_labels (good : legal δ σ R w) (pos : 0 < K) (y : Q) :
    (R.filter fun x ↦ run δ w x = y).card ≤ 2 := by
  let S := R.filter fun x ↦ run δ w x = y
  have h : legal δ σ S w := fun x hx x' hx' ↦
    good x (mem_filter.mp hx).1 x' (mem_filter.mp hx').1
  have g : (go δ S w).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_go.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_go.mp hj
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hb).2.symm
  exact (h.count pos).trans (by omega)

/-- Each distinct word pays just once, even if multiple columns are selected. -/
theorem visit_price (ok : paid δ R σ θ) (pos : 0 < K)
    (z : List A) (T : Finset (List A × Q)) (t : List A) :
    ((visit δ z T R t).card : ℝ) ≤ 2*T.card +
      ∑ w ∈ T.image Prod.fst, θ * (t ++ (w ++ z)).length := by
  obtain ⟨F,_,all⟩ := ok.tracks (empty_subset _)
  let word (w : List A) := t ++ (w ++ z)
  let G (j : List A × Q) := (F (word j.1)).filter fun x ↦ run δ (word j.1) x = j.2
  let E (w : List A) := R \ F (word w)
  let W := T.image Prod.fst
  have sub : visit δ z T R t ⊆ T.biUnion G ∪ W.biUnion E := by
    intro x hx
    obtain ⟨hr,j,hj,eq⟩ := mem_filter.mp hx
    by_cases l : x ∈ F (word j.1)
    · have e : run δ (word j.1) x = j.2 := by
        rw [show word j.1 = t ++ (j.1 ++ z) from rfl,run_cat]
        exact eq
      exact mem_union_left _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨l,e⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨j.1,mem_image_of_mem _ hj,mem_sdiff.mpr ⟨hr,l⟩⟩)
  have gd : (T.biUnion G).card ≤ T.card * 2 := by
    exact card_biUnion_le_card_mul _ _ _ fun j _ ↦
      few_labels (all (word j.1)).2.2.1 pos j.2
  have size := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add gd (card_biUnion_le (s:=W) (t:=E))))
  have cast := Nat.cast_le (α:=ℝ) |>.mpr size
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_comm _ (2 : ℝ),Nat.cast_sum] at cast
  exact cast.trans (add_le_add le_rfl (sum_le_sum fun w _ ↦ (all (word w)).2.2.2.2))

theorem Library.charge (lib : Library δ z B h k e L) (mv : menu B h U)
    (d : Delta δ z L U e T) (ok : paid δ R σ θ) (pos : 0 < K) (nn : 0 ≤ θ)
    (t : List A) :
    ((visit δ z T R t).card : ℝ) ≤ 2*e +
      (h * (h+1)^k : ℕ) * (θ * (t.length + B + k*B + z.length : ℕ)) := by
  let W := T.image Prod.fst
  have sub : W ⊆ shift U L := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact (mem_product.mp (d.sub hj)).1
  have size : W.card ≤ h * (h+1)^k := (card_le_card sub).trans
    ((shift_card _ _).trans (Nat.mul_le_mul mv.1 lib.size))
  refine (visit_price ok pos z T t).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d.size) (by norm_num)
  set g := θ * ((t.length + B + k*B + z.length : ℕ) : ℝ)
  have ng : 0 ≤ g := mul_nonneg nn (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr size) ng)
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul W _ g ?_
  intro w hw
  obtain ⟨u,hu,v,hv,rfl⟩ := shift_mem.mp (sub hw)
  have cu := mv.2 u hu
  have cv := lib.cost v hv
  apply mul_le_mul_of_nonneg_left _ nn
  apply Nat.cast_le.mpr
  simp only [List.length_append]
  omega

end Cerny189.Follow
