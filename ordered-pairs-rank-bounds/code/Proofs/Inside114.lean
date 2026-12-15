/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Trace114

/-!
# Counting both ends of the previous edges in either color class
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable {T E : ℕ → Finset Q} {J : Finset ℕ}

/-- At time t all the earlier marks incident with x use distinct neighbors of x. -/
theorem Trail.incident_le (G : Trail δ b L T E) (valid : t ≤ L)
    (past : J ⊆ range t) (S : Finset Q) (x : Q) :
    (incident E J S x).card ≤ (near δ S t x).card := by
  let F := incident E J S x
  have other (i : ℕ) (m : i ∈ F) : ∃ y ∈ near δ S t x, E i = {x,y} := by
    obtain ⟨mi,hx,h⟩ := mem_filter.mp m
    have before := mem_range.mp (past mi)
    have il := before.trans_le valid
    obtain ⟨a,c,_,eq⟩ := card_eq_two.mp (G.pair _ il)
    have choose : ∃ y, E i = {x,y} := by
      rw [eq] at hx ⊢
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨_,rfl⟩
      rw [mem_singleton] at hx
      exact ⟨a,by rw [hx,pair_comm]⟩
    obtain ⟨y,xy⟩ := choose
    have hy : y ∈ E i := by rw [xy]; simp
    exact ⟨y,mem_near.mpr ⟨h hy,(G.meet i il _ hx _ hy).extend before⟩,xy⟩
  let _ : Nonempty Q := ⟨x⟩
  choose! f mf ef using other
  exact card_le_card_of_injOn f mf fun i mi j mj eq ↦
    G.simple ((mem_range.mp (past (mem_filter.mp mi).1)).trans_le valid)
      ((mem_range.mp (past (mem_filter.mp mj).1)).trans_le valid)
      (by rw [ef i mi,ef j mj,eq])

/-- Counting ordered incidences, including all the harmless diagonal terms. -/
def links (δ : A → Q → Q) (t : ℕ) (S T : Finset Q) :=
  ∑ x ∈ S, (near δ T t x).card

theorem Trail.both (G : Trail δ b L T E) (valid : t ≤ L)
    (past : J ⊆ range t) (S : Finset Q) :
    2*(J.filter fun i ↦ E i ⊆ S).card ≤ links δ t S S := by
  let I := J.filter fun i ↦ E i ⊆ S
  have count (i : ℕ) (mi : i ∈ I) :
      (∑ x ∈ S, if x ∈ E i then 1 else 0) = (2:ℕ) := by
    obtain ⟨mj,h⟩ := mem_filter.mp mi
    rw [← sum_filter,show S.filter (fun x ↦ x ∈ E i) = E i from
      Finset.ext fun x ↦ by simp only [mem_filter]; exact and_iff_right_of_imp (fun m ↦ h m)]
    simpa using G.pair i ((mem_range.mp (past mj)).trans_le valid)
  have c : 2*I.card = ∑ i ∈ I, ∑ x ∈ S, if x ∈ E i then 1 else 0 := by
    rw [sum_congr rfl count]
    simp [Nat.mul_comm]
  change 2*I.card ≤ _
  rw [c,sum_comm]
  apply sum_le_sum
  intro x _
  rw [← sum_filter]
  have eq : I.filter (fun i ↦ x ∈ E i) = incident E J S x := by
    ext i
    simp only [I,incident,mem_filter]
    tauto
  rw [eq]
  simpa using G.incident_le valid past S x

omit [DecidableEq Q] in
theorem links_symm (δ : A → Q → Q) (t : ℕ) (S T : Finset Q) :
    links δ t S T = links δ t T S := by
  classical
  simp only [links,near,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [show MeetBy δ t y x ↔ MeetBy δ t x y from ⟨MeetBy.swap,MeetBy.swap⟩]

theorem links_total (sub : S ⊆ Y) (δ : A → Q → Q) (t : ℕ) :
    links δ t S S + links δ t (Y \ S) (Y \ S) + 2*links δ t S (Y \ S)
      ≤ Y.card * peak δ Y t := by
  have count (x : Q) (mem : x ∈ Y) : (near δ S t x).card + (near δ (Y \ S) t x).card ≤ peak δ Y t
      := by
    have dis : Disjoint (near δ S t x) (near δ (Y \ S) t x) :=
      disjoint_left.mpr fun y u h ↦ (mem_sdiff.mp (near_sub _ _ _ _ h)).2
        (near_sub _ _ _ _ u)
    rw [← card_union_of_disjoint dis]
    apply le_trans _ (card_near mem ..)
    apply card_le_card
    intro y m
    rcases mem_union.mp m with a|a
    · obtain ⟨my,l⟩ := mem_near.mp a
      exact mem_near.mpr ⟨sub my,l⟩
    obtain ⟨my,l⟩ := mem_near.mp a
    exact mem_near.mpr ⟨(mem_sdiff.mp my).1,l⟩

  have first (U : Finset Q) (s : U ⊆ Y) :
      links δ t U S + links δ t U (Y \ S) ≤ U.card * peak δ Y t := by
    unfold links
    rw [← sum_add_distrib]
    simpa using sum_le_card_nsmul U (fun x ↦
      (near δ S t x).card+(near δ (Y \ S) t x).card) (peak δ Y t)
      (fun x m ↦ count x (s m))
  have both := Nat.add_le_add (first S sub) (first (Y \ S) sdiff_subset)
  rw [links_symm δ t (Y \ S) S,← Nat.add_mul,Nat.add_comm S.card,
    card_sdiff_add_card_eq_card sub] at both
  omega

theorem Trail.mono_edges (G : Trail δ b L T E) (valid : t ≤ L)
    (past : J ⊆ range t) (sub : S ⊆ Y) (ground : ∀ i ∈ J, E i ⊆ Y) :
    2*(inside E J S).card + 2*links δ t S (Y \ S) ≤ Y.card * peak δ Y t := by
  have cover : inside E J S ⊆ J.filter (fun i ↦ E i ⊆ S) ∪ J.filter (fun i ↦ E i ⊆ Y \ S) := by
    intro i mi
    obtain ⟨m,h|h⟩ := mem_filter.mp mi
    · exact mem_union_left _ (mem_filter.mpr ⟨m,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,fun _ me ↦ mem_sdiff.mpr
      ⟨ground i m me,fun ms ↦ disjoint_left.mp h me ms⟩⟩)
  have size := (card_le_card cover).trans (card_union_le ..)
  have a := G.both valid past S
  have c := G.both valid past (Y \ S)
  have z := links_total sub δ t
  omega

end Cerny114
