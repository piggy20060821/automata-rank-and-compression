/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rows105

/-!
# Joint bridge deadline on a forward-invariant portion of the state space
-/

@[expose] public section

noncomputable section

namespace Cerny105

open Finset Cerny104 Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {S D : Finset Q} {i j : ℕ} {w v : List A}

namespace Rows

variable {f : Q → Q}

def Tests (δ : A → Q → Q) (S : Finset Q) (f : Q → Q) (i : ℕ) : Prop :=
  ∀ v : List A, v.length ≤ i → (go δ S v).image f = S

omit [Fintype Q] in
theorem Tests.rest (t : Tests δ S f i) : S.image f = S := by
  simpa using t [] (Nat.zero_le _)

omit [Fintype Q] in
theorem Tests.inj (t : Tests δ S f i) : Set.InjOn f ↑S :=
  injOn_of_card_image_eq (congrArg Finset.card t.rest)

theorem marks (S : Finset Q) (f : Q → Q) (c : S.image f = S) : push f (mark S) = mark S := by
  change push f (row S id) = _
  rw [push_row,Function.comp_id,row_full (congrArg Finset.card c),c]

theorem Tests.kernel (t : Tests δ S f i) : space δ S i ≤ LinearMap.ker (push f) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  change push f (delta δ S v) = 0
  have e : S.image (f ∘ run δ v) = S := by rw [← image_image]; exact t v hv
  rw [delta,map_sub,push_row,marks S f t.rest,row_full (congrArg Finset.card e),e,sub_self]

omit [Fintype Q] in
theorem support (cl : Closed δ D) (sub : S ⊆ D) {x : Q} (miss : x ∉ D)
    {v : Q → ℚ} (mem : v ∈ space δ S i) : v x = 0 := by
  let atX : (Q → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj x
  suffices l : space δ S i ≤ LinearMap.ker atX from l mem
  apply Submodule.span_le.mpr
  rintro _ ⟨w,_,rfl⟩
  change delta δ S w x = 0
  have bad : x ∉ S.image (run δ w) :=
    fun k ↦ miss (cl.words w (go_mono δ sub w k))
  simp [delta,row_zero _ bad,mark_apply,show x ∉ S from fun j ↦ miss (sub j)]

theorem Tests.cap (t : Tests δ S f i) (cl : Closed δ D) (sub : S ⊆ D) :
    finrank ℚ (space δ S i) ≤ D.card-S.card := by
  let r : (space δ S i) →ₗ[ℚ] (↥(D \ S) → ℚ) :=
    { toFun := fun v x ↦ v.val x.val
      map_add' := fun v w ↦ rfl
      map_smul' := fun c v ↦ rfl }
  have ri : Function.Injective r := by
    apply (injective_iff_map_eq_zero r).mpr
    intro x hx
    have away (y : Q) (n : y ∉ S) : x.val y = 0 := by
      by_cases b : y ∈ D
      · exact congrFun hx ⟨y,mem_sdiff.mpr ⟨b,n⟩⟩
      exact support cl sub b x.property
    have zero : push f x.val = 0 := t.kernel x.property
    apply Subtype.ext
    funext y
    change x.val y = 0
    by_cases hy : y ∈ S
    · have e := congrFun zero (f y)
      rw [push_apply,sum_eq_single y] at e
      · simpa using e
      · intro z _ neq
        split
        · rename_i p
          exact away z (fun hz ↦ neq (t.inj hz hy p))
        rfl
      simp
    exact away y hy
  have l := LinearMap.finrank_le_finrank_of_injective ri
  rw [finrank_pi,Fintype.card_coe,card_sdiff_of_subset sub] at l
  exact l

theorem Tests.outside (t : Tests δ S f i) (drop : (go δ S w).card < S.card) :
    delta δ S w ∉ space δ S i := by
  intro mem
  have low : ((go δ S w).image f).card < S.card := lt_of_le_of_lt card_image_le drop
  obtain ⟨x,hx,n⟩ := not_subset.mp (mt card_le_card (not_le.mpr low))
  have z : push f (delta δ S w) = 0 := t.kernel mem
  rw [delta,map_sub,push_row,marks S f t.rest,sub_eq_zero] at z
  rw [go,image_image] at n
  have e := congrFun z x
  simp [row_zero _ n,mark_apply,hx] at e

theorem Tests.bill (t : Tests δ S f j) (cl : Closed δ D) (sub : S ⊆ D)
    (drop : (go δ S w).card < S.card) (ij : i ≤ j) :
    finrank ℚ (space δ S i) + (j-i) ≤ D.card-S.card :=
  (growth (t.outside drop) ij).trans (t.cap cl sub)

theorem bridge (cl : Closed δ D) (g : D.image f = S) (sub : S ⊆ D)
    (drop : (go δ S w).card < S.card) :
    ∃ v : List A, v.length ≤ D.card-S.card+1 ∧ ((go δ S v).image f).card < S.card := by
  by_contra! h
  have t : Tests δ S f (D.card-S.card+1) := by
    intro v hv
    apply eq_of_subset_of_card_le _ (h v hv)
    have e := image_subset_image (f:=f) ((go_mono δ sub v).trans (cl.words v))
    exact e.trans (le_of_eq g)
  have k := t.bill cl sub drop (Nat.zero_le _)
  omega

end Rows

theorem all_closed (δ : A → Q → Q) : Closed δ univ := fun _ ↦ subset_univ _

theorem bridge (δ : A → Q → Q) (f : List A) (drop : (out δ w).card < (out δ f).card) :
    ∃ v : List A, v.length ≤ Fintype.card Q-(out δ f).card+1 ∧
      (out δ (f++v++f)).card < (out δ f).card := by
  have low := lt_of_le_of_lt (card_le_card (go_sub δ (out δ f) w)) drop
  obtain ⟨v,h,c⟩ := Rows.bridge (all_closed δ)
    (f:=run δ f) (show univ.image (run δ f) = out δ f from rfl) (subset_univ _) low
  rw [card_univ] at h
  exact ⟨v,h,by rw [out_append,out_append]; exact c⟩

#print axioms bridge

end Cerny105

