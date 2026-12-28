/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Anchors175

/-!
# Trace counts on a fixed ground set by deleting a coordinate
-/

@[expose] public section

noncomputable section

namespace Cerny176.Traces

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny175.Requests
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S P B Z : Finset Q} {u v w : List A} {q x y : Q}
    {s t c p σ θ ε : ℝ} {a b d h k j m n l r J D L : ℕ}
    {F G : Finset (Finset Q)}

/-- Restriction to the named points. -/
def traces (F : Finset (Finset Q)) (X : Finset Q) : Finset (Finset Q) :=
  F.image fun Y ↦ X ∩ Y

/-- All patterns on X occur. -/
def Full (F : Finset (Finset Q)) (X : Finset Q) : Prop :=
  ∀ Y ⊆ X, ∃ S ∈ F, X ∩ S = Y

/-- An upper bound on VC dimension. -/
def Limited (F : Finset (Finset Q)) (d : ℕ) : Prop :=
  ∀ X, Full F X → #X ≤ d

/-- The number of subsets of cardinality at most d. -/
def tally (n d : ℕ) : ℕ := ∑ i ∈ range (d+1), n.choose i

omit [Fintype Q] in
theorem Full.sub (h : Full F X) : ∃ S ∈ F, X ⊆ S := by
  obtain ⟨S,hs,same⟩ := h X (Subset.refl _)
  exact ⟨S,hs,inter_eq_left.mp same⟩

omit [Fintype Q] in
theorem Limited.traces (h : Limited F d) (X : Finset Q) :
    Limited (Cerny176.Traces.traces F X) d := by
  intro Y hy
  obtain ⟨T,ht,sub⟩ := hy.sub
  obtain ⟨S,_,rfl⟩ := mem_image.mp ht
  have yx : Y ⊆ X := sub.trans inter_subset_left
  apply h
  intro B hb
  obtain ⟨V,hv,eq⟩ := hy B hb
  obtain ⟨A',ha,rfl⟩ := mem_image.mp hv
  rw [← inter_assoc,inter_eq_left.mpr yx] at eq
  exact ⟨A',ha,eq⟩

theorem tally_succ (n d : ℕ) :
    tally (n+1) (d+1) = tally n (d+1) + tally n d := by
  induction d with
  | zero => simp [tally,sum_range_succ]; omega
  | succ d ih =>
    unfold tally at *
    rw [sum_range_succ,sum_range_succ (fun i ↦ n.choose i) (d+1+1),
      ih,Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    have eq := sum_range_succ (fun i ↦ n.choose i) (d+1)
    omega

omit [Fintype Q] in
theorem delete_step (hx : x ∉ X)
    (inside : ∀ S ∈ F, S ⊆ insert x X) (h : Limited F d) :
    ∃ A' B' : Finset (Finset Q), #F ≤ #A' + #B' ∧
      (∀ S ∈ A', S ⊆ X) ∧ (∀ S ∈ B', S ⊆ X) ∧
      Limited A' d ∧ (∀ S, Full B' S → #S+1 ≤ d) := by
  let U := X.powerset.filter (fun S ↦ S ∈ F)
  let V := X.powerset.filter (fun S ↦ insert x S ∈ F)
  have insU : ∀ S ∈ U, S ⊆ X := fun _ hs ↦ mem_powerset.mp (mem_filter.mp hs).1
  have insV : ∀ S ∈ V, S ⊆ X := fun _ hs ↦ mem_powerset.mp (mem_filter.mp hs).1
  have sm : ∀ S ∈ U ∪ V, S ⊆ X := by
    intro S hs
    exact (mem_union.mp hs).elim (insU S) (insV S)
  refine ⟨U ∪ V,U ∩ V,?_,sm,fun S hs ↦ insU S (mem_inter.mp hs).1,?_,?_⟩
  · have cover : F ⊆ U ∪ V.image (insert x) := by
      intro S hs
      have sub := inside S hs
      by_cases mem : x ∈ S
      · apply mem_union_right
        apply mem_image.mpr
        refine ⟨S.erase x,mem_filter.mpr ⟨mem_powerset.mpr ?_,by rw [insert_erase mem];exact hs⟩,
          insert_erase mem⟩
        intro q hq
        obtain ⟨ne,inq⟩ := mem_erase.mp hq
        exact (mem_insert.mp (sub inq)).resolve_left ne
      · apply mem_union_left
        refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hs⟩
        intro q hq
        exact (mem_insert.mp (sub hq)).resolve_left (fun eq ↦ mem (eq ▸ hq))
    rw [card_union_add_card_inter]
    exact (card_le_card cover).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_image_le _))
  · intro S full
    obtain ⟨D',hd,sub⟩ := full.sub
    have nx : x ∉ S := fun h' ↦ hx (sm D' hd (sub h'))
    apply h
    intro Y hy
    obtain ⟨T,ht,eq⟩ := full Y hy
    rcases mem_union.mp ht with left|right
    · exact ⟨T,(mem_filter.mp left).2,eq⟩
    · refine ⟨insert x T,(mem_filter.mp right).2,?_⟩
      rw [← eq]
      ext z
      by_cases ze : z = x
      · subst z
        simp [nx]
      · simp [ze]
  · intro S full
    obtain ⟨D',hd,sub⟩ := full.sub
    have nx : x ∉ S := fun h' ↦ hx (insU D' (mem_inter.mp hd).1 (sub h'))
    rw [← card_insert_of_notMem nx]
    apply h
    intro Y hy
    have yx : Y.erase x ⊆ S := by
      intro q hq
      obtain ⟨ne,yes⟩ := mem_erase.mp hq
      exact (mem_insert.mp (hy yes)).resolve_left ne
    obtain ⟨T,ht,eq⟩ := full _ yx
    obtain ⟨left,right⟩ := mem_inter.mp ht
    have nt : x ∉ T := fun h' ↦ hx (insU T left h')
    by_cases yes : x ∈ Y
    · refine ⟨insert x T,(mem_filter.mp right).2,?_⟩
      rw [← insert_inter_distrib,eq,insert_erase yes]
    · refine ⟨T,(mem_filter.mp left).2,?_⟩
      rw [erase_eq_of_notMem yes] at eq
      rw [← eq]
      ext z
      by_cases ze : z = x
      · subst z
        simp [nt]
      · simp [ze]

omit [Fintype Q] in
theorem tally_bound (X : Finset Q) (inside : ∀ S ∈ F, S ⊆ X)
    (h : Limited F d) : #F ≤ tally #X d := by
  induction X using Finset.induction_on generalizing d F with
  | empty =>
    have sub : F ⊆ {∅} := by
      intro S hs
      simp only [mem_singleton]
      exact Subset.antisymm (inside S hs) (empty_subset _)
    have card : #F ≤ 1 := by simpa using card_le_card sub
    have pos := single_le_sum (s := range (d+1)) (f := fun i ↦ (#(∅ : Finset Q)).choose i)
      (fun i _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.zero_lt_succ d))
    rw [Nat.choose_zero_right] at pos
    exact card.trans pos
  | @insert x X hx ih =>
    obtain ⟨U,V,sum,us,vs,uu,vv⟩ := delete_step hx inside h
    have ucard := ih us uu
    rw [card_insert_of_notMem hx]
    cases d with
    | zero =>
      have vzero : V = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro T ht
        have full : Full V ∅ := by
          intro S hs
          rw [Subset.antisymm hs (empty_subset _)]
          exact ⟨T,ht,empty_inter _⟩
        have := vv _ full
        omega
      rw [vzero,card_empty,add_zero] at sum
      simpa [tally] using sum.trans ucard
    | succ d =>
      have vcard := ih vs (show Limited V d from
        fun S full ↦ Nat.le_of_succ_le_succ (vv S full))
      rw [tally_succ]
      exact sum.trans (Nat.add_le_add ucard vcard)

omit [Fintype Q] in
theorem trace_bound (h : Limited F d) (X : Finset Q) :
    #(traces F X) ≤ tally #X d := by
  refine tally_bound X ?_ (h.traces X)
  intro S hs
  obtain ⟨T,_,rfl⟩ := mem_image.mp hs
  exact inter_subset_left

#print axioms delete_step
#print axioms trace_bound

end Cerny176.Traces
