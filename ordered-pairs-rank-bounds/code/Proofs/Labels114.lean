/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Calm114

/-!
# A different subset of the short image for every step of a geodesic
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

/-- Color by the images under v of the b live states at this cut. -/
def label (δ : A → Q → Q) (v : List A) (X : Finset Q) :=
  (out δ v).filter fun y ↦ run δ v y ∈ go δ X v

theorem label_sub (δ : A → Q → Q) (v : List A) (X : Finset Q) :
    label δ v X ⊆ out δ v := filter_subset ..

theorem label_mem (h : x ∈ X) (g : x ∈ out δ v) : x ∈ label δ v X :=
  mem_filter.mpr ⟨g,run_mem h ..⟩

theorem Stable.label_size (P : Stable δ v e) (wait : v.length ≤ t) (hard : Hard δ X t) :
    X.card ≤ (label δ v X).card + e := by
  let R := out δ v
  let W := go δ R v
  let T := go δ X v
  have keep : T.card = X.card := hard_iff.mp hard _ wait
  have distinct : (W ∩ T).card ≤ (label δ v X).card := by
    apply card_le_card_of_surjOn (run δ v)
    intro x m
    obtain ⟨u,h⟩ := mem_inter.mp m
    obtain ⟨y,my,rfl⟩ := mem_go.mp u
    exact ⟨y,mem_filter.mpr ⟨my,h⟩,rfl⟩
  have total : (W ∪ T).card ≤ R.card :=
    card_le_card (union_subset (go_sub ..) (go_sub ..))
  have hi : R.card ≤ W.card + e := by
    have c := P.rank (v++v) (by rw [List.length_append]; omega)
    rwa [out_append] at c
  have := card_inter_add_card_union W T
  omega

theorem Stable.cross_one (P : Stable δ v e) (h : Hard δ X t) (time : Calm δ v e t)
    (mx : x ∈ label δ v X) :
    peak δ (out δ v) t ≤ (near δ (out δ v \ label δ v X) t x).card + (2*e+1) := by
  let R := out δ v
  let p := t-width Q v
  have before : peak δ R p ≤ (near δ (R \ label δ v X) t x).card + e+1 := by
    apply Finset.sup_le
    intro z mz
    obtain ⟨a,_,eq⟩ := mem_go.mp mz
    obtain ⟨u,du,take⟩ := P.sc.short (run δ v x) a
    let w := v++u++v
    have c : w.length ≤ width Q v := by
      simp only [w,List.length_append,width]
      omega
    have expire : w.length+p ≤ t := by
      have := time.1
      unfold p
      omega
    have center : run δ w x = z := by simp only [w,run_cat,Function.comp_apply,take,eq]
    let G := go δ R w
    let U := near δ R p z
    have back : R.card ≤ G.card + e := by
      have a := P.rank (v++w) (by rw [List.length_append]; unfold width at c; omega)
      rwa [out_append] at a
    have closed : G ⊆ R := by
      unfold G w
      rw [go_append]
      exact go_sub ..
    have budget : (G ∪ U).card ≤ R.card := card_le_card (union_subset closed (near_sub ..))
    have recov : ((G ∩ U).erase z).card ≤ (near δ (R \ label δ v X) t x).card := by
      apply card_le_card_of_surjOn (run δ w)
      intro r mr
      obtain ⟨ne,m⟩ := mem_erase.mp mr
      obtain ⟨a',h'⟩ := mem_inter.mp m
      obtain ⟨y,my,rfl⟩ := mem_go.mp a'
      have touch : MeetBy δ p (run δ w x) (run δ w y) := center.symm ▸ (mem_near.mp h').2
      have apart : y ∉ label δ v X := by
        intro b'
        have vx : run δ v x ∈ go δ X v := (mem_filter.mp mx).2
        have vy : run δ v y ∈ go δ X v := (mem_filter.mp b').2
        obtain ⟨i,mi,ix⟩ := mem_go.mp vx
        obtain ⟨j,mj,jy⟩ := mem_go.mp vy
        have pe : run δ w i = run δ w x := by
          simp only [w,run_cat,Function.comp_apply,ix]
        have qe : run δ w j = run δ w y := by
          simp only [w,run_cat,Function.comp_apply,jy]
        have ij : i = j := h mi mj (MeetBy.before (w:=w) (by rw [pe,qe]; exact touch) expire)
        exact ne (qe.symm.trans ((congrArg (run δ w) ij.symm).trans (pe.trans center)))
      exact ⟨y,mem_near.mpr ⟨mem_sdiff.mpr ⟨my,apart⟩,touch.before expire⟩,rfl⟩
    have glue := card_inter_add_card_union G U
    have loss : (G ∩ U).card ≤ ((G ∩ U).erase z).card + 1 :=
      by
        by_cases h : z ∈ G ∩ U
        · exact (card_erase_add_one h).symm.le
        rw [erase_eq_of_notMem h]
        omega
    change U.card ≤ _
    omega
  have g : peak δ R t ≤ peak δ R p + e := time.2
  dsimp only [R] at before g
  omega

theorem Stable.crowd (P : Stable δ v e) (h : Hard δ X t) (time : Calm δ v e t)
    (mx : x ∈ label δ v X) :
    (near δ (label δ v X) t x).card ≤ 2*e+1 := by
  have hit := P.cross_one h time mx
  have dis : Disjoint (near δ (label δ v X) t x) (near δ (out δ v \ label δ v X) t x) :=
    disjoint_left.mpr fun _ ma mb ↦ (mem_sdiff.mp (near_sub _ _ _ _ mb)).2 (near_sub _ _ _ _ ma)
  have inc : near δ (label δ v X) t x ∪ near δ (out δ v \ label δ v X) t x ⊆
      near δ (out δ v) t x := by
    intro a m
    rcases mem_union.mp m with g|g
    · obtain ⟨i,j⟩ := mem_near.mp g
      exact mem_near.mpr ⟨label_sub _ _ _ i,j⟩
    obtain ⟨i,j⟩ := mem_near.mp g
    exact mem_near.mpr ⟨(mem_sdiff.mp i).1,j⟩
  have a := (card_le_card inc).trans (card_near (label_sub _ _ _ mx) δ t)
  rw [card_union_of_disjoint dis] at a
  omega

end Cerny114
