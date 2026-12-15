/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Partition117

/-!
# Recursive estimate for marks straddling a fixed cut
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}

private theorem pay_split {f g g' b c c' m u v w d q : ℕ}
    (left : u ≤ g+b) (right : v ≤ g'+c) (sum : m ≤ u+v+w)
    (extra : b+c ≤ c'+d) (t : 2*w ≤ d+2)
    (dz : d ≤ q) (bill : g+g'+2*q+1 ≤ f) :
    m ≤ f+c' := by omega

theorem Run.region (R : Run E N K C I Y z h a)
    (scale : 2*a+1 ≤ h) (limit : Y.card ≤ 2^p*h)
    (uy : U ⊆ Y) (tu : T ⊆ U) (sub : J ⊆ I)
    (here : ∀ j ∈ J, E j ⊆ T) (cross : Cross E J F)
    (large : ∀ j ∈ J, 3*h ≤ K j) (clock : ∀ j ∈ J, j ≤ t) :
    J.card ≤ fuel z h p U.card + account (N t) F U T := by
  induction T using Finset.strongInductionOn generalizing J U t with
  | _ T ih =>
    by_cases small : J = ∅
    · simp [small]
    let i := J.max' (nonempty_iff_ne_empty.mpr small)
    have mi : i ∈ J := max'_mem ..
    have last : ∀ j ∈ J, j ≤ i := fun j mj ↦ le_max' J j mj
    apply le_trans _ (Nat.add_le_add_left
      (account_le (R.nested i t (clock i mi)) F U T) _)
    have child (V W : Finset Q) (ss : W ⊂ T) (vu : V ⊆ U) (wv : W ⊆ V) :
        (kept E J W).card ≤ fuel z h p V.card + account (N i) F V W := by
      have kk : kept E J W ⊆ J := filter_subset ..
      exact ih W ss (vu.trans uy) wv (kk.trans sub) (fun _ e ↦ (mem_filter.mp e).2)
        (cross.sub kk) (fun j e ↦ large j (kk e)) (fun j e ↦ last j (kk e))
    by_cases cheap : ∃ x ∈ E i, (touches E J x).card ≤ (spent (N i) F U x).card
    · obtain ⟨x,mx,hx⟩ := cheap
      have xt := here _ mi mx
      have b := child U (T.erase x) (erase_ssubset xt)
        (Subset.refl _) ((erase_subset ..).trans tu)
      have k := keep_erase here x
      rw [← account_erase xt]
      omega
    have heavy (x : Q) (m : x ∈ E i) : (spent (N i) F U x).card < (touches E J x).card :=
      lt_of_not_ge (fun u ↦ cheap ⟨x,m,u⟩)
    obtain ⟨x,mx,y,my,l,r⟩ :=
      cross.compare mi (R.pair _ (sub mi)) (R.pivot _ (sub mi))
    let P := side F (C i)
    have ss : T.filter P ⊂ T :=
      (ssubset_iff_of_subset (filter_subset ..)).mpr
        ⟨y,here _ mi my,fun e ↦ r (mem_filter.mp e).2⟩
    have other : T.filter (fun x ↦ ¬P x) ⊂ T :=
      (ssubset_iff_of_subset (filter_subset ..)).mpr
        ⟨x,here _ mi mx,fun e ↦ (mem_filter.mp e).2 l⟩
    have left := child (U.filter P) _ ss (filter_subset ..) (filter_subset_filter _ tu)
    have right := child (U.filter (fun x ↦ ¬P x)) _ other
      (filter_subset ..) (filter_subset_filter _ tu)
    exact pay_split left right (cross.count (fun j mj ↦ R.pair j (sub mj)) here (C i))
      (account_split _ (tu.trans uy) F U (C i)) (R.mono_charge sub (sub mi) last (C i))
      (R.budget i (sub mi))
      (R.fund sub mi last (fun j mj ↦ (here j mj).trans tu) cross (large i mi) scale
        ((card_le_card uy).trans limit) heavy)

end Cerny117
