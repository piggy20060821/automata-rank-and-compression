/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import EarlyCount

/-! # Three forbidden pairs in the finite compression tail -/

@[expose] public section

namespace Cerny204.ThreeSteps

open Finset Cerny202.Wide Cerny203.Wide Cerny204.Wide
open scoped Classical

variable {Q L : Type*} [DecidableEq Q] [Fintype Q] {k : ℕ} {S e f g : Finset Q}
  {F : L → Q → Q}

theorem finite_late (hs : S ∈ late F k 4) :
    ∃ w : List L, Short F S w ∧ 4 ≤ w.length := by
  have high := (mem_late.mp hs).2
  have has : ∃ v, (move F S v).card < S.card := by
    by_contra none
    have no : ¬∃ j : ℕ, ∃ w : List L, w.length = j ∧ (move F S w).card < S.card := by
      rintro ⟨_, w, _, h⟩
      exact none ⟨w, h⟩
    rw [cost, dite_eq_right no] at high
    omega
  obtain ⟨v, first, len⟩ := short_exists has
  exact ⟨v,first,high.trans_eq len.symm⟩

def Missing (F : L → Q → Q) (k : ℕ) (e : Finset Q) : Prop :=
  ∀ S ∈ late F k 4, ¬e ⊆ S

theorem no_fast {v : List L} (h : v.length ≤ 3)
    (loss : (move F e v).card < e.card) : Missing F k e := by
  intro S hs incl
  obtain ⟨w,first,len⟩ := finite_late hs
  have := first.least v (loss_of_subset incl loss)
  omega

/- Two distinct edges through z have only z in common. -/
omit [Fintype Q] in
theorem one_centre {z : Q} (he : e.card = 2) (hf : f.card = 2)
    (diff : e ≠ f) (a : z ∈ e) (b : z ∈ f) : e ∩ f = {z} := by
  have sub : ({z} : Finset Q) ⊆ e ∩ f := singleton_subset_iff.mpr (mem_inter.mpr ⟨a,b⟩)
  have p := pair_union he hf diff
  have t := card_union_add_card_inter e f
  exact (eq_of_subset_of_card_le sub (by rw [card_singleton]; omega)).symm

/-- If no pair avoiding z is missing, deleting z leaves a full invariant set.
This uses the one- and two-step pairs. Each letter must be injective on this
set, and its image must still avoid both pairs. -/
theorem invariant_off {z : Q}
    (centre : e ∩ f = {z}) (pe : ∃ v, List.length v ≤ 2 ∧ (move F e v).card < e.card)
    (pf : ∃ v, List.length v ≤ 2 ∧ (move F f v).card < f.card)
    (all : ∀ d : Finset Q, d.card = 2 → z ∉ d → ∃ S ∈ late F k 4, d ⊆ S)
    (a : L) : move F ({z} : Finset Q)ᶜ [a] = ({z} : Finset Q)ᶜ := by
  let U := ({z} : Finset Q)ᶜ
  have unshrunk (w : List L) (len : w.length ≤ 3) : (move F U w).card = U.card := by
    refine (size_le ..).antisymm (le_of_not_gt ?_)
    intro loss
    obtain ⟨v, first, _⟩ := short_exists ⟨w,loss⟩
    obtain ⟨d, sz, sub, path⟩ := first.mark
    obtain ⟨S, hs, incl⟩ := all d sz (fun h ↦ (mem_compl.mp (sub h)) (mem_singleton_self _))
    exact no_fast ((first.least w loss).trans len) path.loss S hs incl
  let V := move F U [a]
  have sizes : V.card = U.card := unshrunk [a] (by simp)
  have avoid (d : Finset Q) (h : ∃ v, List.length v ≤ 2 ∧ (move F d v).card < d.card) :
      ¬d ⊆ V := by
    rintro sub
    obtain ⟨v, hv, loss⟩ := h
    have eq := unshrunk ([a] ++ v) (by simp; omega)
    rw [move_append] at eq
    exact (loss_of_subset sub loss).ne (eq.trans sizes.symm)
  have small : Vᶜ.card ≤ 1 := by
    rw [card_compl,sizes]
    unfold U
    rw [card_compl,card_singleton]
    omega
  obtain ⟨x, ex, ox⟩ := not_subset.mp (avoid e pe)
  obtain ⟨y, fy, oy⟩ := not_subset.mp (avoid f pf)
  have xy := card_le_one.mp small x (mem_compl.mpr ox) y (mem_compl.mpr oy)
  have xz := mem_inter.mpr (show x ∈ e ∧ x ∈ f from ⟨ex, xy.symm ▸ fy⟩)
  rw [centre, mem_singleton] at xz
  apply eq_of_subset_of_card_le _ sizes.ge
  intro b hb
  exact mem_compl.mpr (fun h ↦ ox ((show x = b from xz.trans (mem_singleton.mp h).symm) ▸ hb))


/-- A third missing pair can be chosen away from the shared endpoint. -/
theorem third_off {z : Q} (he : e.card = 2) (hf : f.card = 2) (diff : e ≠ f)
    (a : z ∈ e) (b : z ∈ f)
    (pe : ∃ v, List.length v ≤ 2 ∧ (move F e v).card < e.card)
    (pf : ∃ v, List.length v ≤ 2 ∧ (move F f v).card < f.card) (k : ℕ) :
    ∃ d : Finset Q, d.card = 2 ∧ z ∉ d ∧ Missing F k d := by
  have centre := one_centre he hf diff a b
  by_contra! no
  have all : ∀ d : Finset Q, d.card = 2 → z ∉ d → ∃ S ∈ late F k 4, d ⊆ S := by
    intro d size miss
    by_contra unseen
    exact no d size miss (fun S h s ↦ unseen ⟨S,h,s⟩)
  let U := ({z} : Finset Q)ᶜ
  have fixed (w : List L) : move F U w = U := by
    induction w with
    | nil => exact move_nil _ _
    | cons l w ih =>
      rw [show l :: w = [l] ++ w from rfl,move_append]
      have fix : move F U [l] = U := invariant_off centre pe pf all l
      rw [fix, ih]
  have u := card_union_add_card_inter e f
  rw [centre,card_singleton] at u
  have sz : ((e ∪ f).erase z).card = 2 := by
    rw [card_erase_of_mem (mem_union.mpr (Or.inl a))]
    omega
  obtain ⟨S, hs, sub⟩ := all _ sz (notMem_erase _ _)
  obtain ⟨w,first,len⟩ := finite_late hs
  have here : z ∈ S := by
    by_contra nz
    have incl : S ⊆ U := by
      intro x hx
      exact mem_compl.mpr (fun h ↦ nz (mem_singleton.mp h ▸ hx))
    exact (loss_of_subset incl first.loss).ne (congrArg card (fixed w))
  obtain ⟨v,hv,loss⟩ := pe
  apply no_fast (k:=k) (by omega : v.length ≤ 3) loss S hs
  intro x hx
  by_cases eq : x = z
  · exact eq.symm ▸ here
  · exact sub (mem_erase.mpr ⟨eq,mem_union.mpr (Or.inl hx)⟩)

/-- Three absent pairs, no point in all three. A pair of price i comes
from following the last i letters in a shortest compression. -/
theorem absent_three (nz : (late F k 4).Nonempty) :
    ∃ e f g : Finset Q, e.card = 2 ∧ f.card = 2 ∧ g.card = 2 ∧
      e ≠ f ∧ e ≠ g ∧ f ≠ g ∧ e ∩ f ∩ g = ∅ ∧
      Missing F k e ∧ Missing F k f ∧ Missing F k g := by
  obtain ⟨S,hs⟩ := nz
  obtain ⟨w,first,len⟩ := finite_late hs
  obtain ⟨d,two,_,path⟩ := first.mark
  have step (i : ℕ) (p : 1 ≤ i) (m : i ≤ 3) :
      ∃ e : Finset Q, e.card = 2 ∧ cost F e = i ∧ Missing F k e ∧
        ∃ v : List L, v.length ≤ i ∧ (move F e v).card < e.card := by
    have s := path.suffix p
    have l : (w.drop (w.length - i)).length = i := by rw [List.length_drop]; omega
    exact ⟨slot F d w i,(slot_size path p).trans two,s.price.trans l,
      no_fast (l.le.trans m) s.loss,_,l.le,s.loss⟩
  obtain ⟨e,he,ce,me,v,pv,lv⟩ := step 1 le_rfl (by decide)
  obtain ⟨f,hf,cf,mf,pf⟩ := step 2 (by decide) (by decide)
  have diff : e ≠ f := fun h ↦ by rw [h,cf] at ce; omega
  by_cases u : (e ∩ f).Nonempty
  · obtain ⟨z,h⟩ := u
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨g,hg,miss,mg⟩ := third_off he hf diff a b ⟨v,by omega,lv⟩ pf k
    refine ⟨e,f,g,he,hf,hg,diff,fun eq ↦ miss (eq ▸ a),fun eq ↦ miss (eq ▸ b),?_,me,mf,mg⟩
    rw [one_centre he hf diff a b]
    exact disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr miss)
  · obtain ⟨g,hg,cg,mg,_⟩ := step 3 (by decide) le_rfl
    exact ⟨e,f,g,he,hf,hg,diff,(fun h ↦ by rw [h,cg] at ce; omega),
      (fun h ↦ by rw [h,cg] at cf; omega),by rw [not_nonempty_iff_eq_empty.mp u,empty_inter],me,mf,mg⟩

theorem four_upper (F : L → Q → Q) (h : k ≤ Fintype.card Q) :
    (late F k 4).card ≤ bound (Fintype.card Q) k := by
  by_cases nz : (late F k 4).Nonempty
  · obtain ⟨e,f,g,he,hf,hg,ab,ac,bc,empty,a,b,c⟩ := absent_three nz
    refine le_trans (card_le_card ?_) (free_bound h he hf hg ab ac bc empty)
    exact fun s hs ↦ mem_free.mpr ⟨(mem_late.mp hs).1, a s hs,b s hs,c s hs⟩
  · rw [not_nonempty_iff_eq_empty.mp nz,card_empty]
    exact Nat.zero_le _

#print axioms four_upper
end Cerny204.ThreeSteps
