/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rank110

/-!
# Splitting an arbitrary closed region into two closed pieces with a paid transient remainder
-/

@[expose] public section

noncomputable section

namespace Cerny110

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable [Fintype Q] {S P : Finset Q}

def Inside (δ : A → Q → Q) (S : Finset Q) :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∃ w : List A, run δ w x = y

omit [Fintype Q] in
theorem by_words (live : ∀ x ∈ S, ∀ w : List A, run δ w x ∈ S) :
    Closed δ S := by
  intro a y my
  obtain ⟨x,h,rfl⟩ := mem_image.mp my
  exact live x h [a]

theorem short_path (reach : ∃ v, run δ v x = y) :
    ∃ v : List A, v.length ≤ Fintype.card Q ∧ run δ v x = y := by
  apply ball_point.mp
  have a : ball δ {x} (Fintype.card Q) ⊆
      ball δ {x} (Fintype.card Q) := Subset.refl _
  have p := card_le_univ (ball δ {x} (Fintype.card Q))
  apply ball_stop a (by rw [card_singleton]; omega)
  obtain ⟨v,l⟩ := reach
  exact mem_forward.mpr ⟨v,mem_go.mpr ⟨_,mem_singleton_self _,l⟩⟩

/-- Pay for each currently outside state at most once. -/
theorem drain (clS : Closed δ S) (clY : Closed δ Y)
    (reach : ∀ x ∈ S, ∃ v, run δ v x ∈ Y) (sub : Y ⊆ S) :
    ∃ w : List A, w.length ≤ (S.card - Y.card)*Fintype.card Q ∧ go δ S w ⊆ Y := by
  have aux : ∀ i (X : Finset Q), X ⊆ S → (X \ Y).card ≤ i →
      ∃ w : List A, w.length ≤ i * Fintype.card Q ∧ go δ X w ⊆ Y := by
    intro i
    induction i with
    | zero =>
      intro X _ c
      have small := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega : (X\Y).card=0))
      exact ⟨[],by simp,by rwa [go_nil]⟩
    | succ i ih =>
      intro X inc lim
      by_cases done : X ⊆ Y
      · exact ⟨[],Nat.zero_le _,by rwa [go_nil]⟩
      obtain ⟨x,mx,ny⟩ := not_subset.mp done
      obtain ⟨v,m⟩ := reach x (inc mx)
      obtain ⟨u,c,l⟩ := short_path (δ:=δ) (x:=x) (y:=run δ v x) ⟨v,rfl⟩
      have here : run δ u x ∈ Y := by rwa [l]
      have z : go δ X u \ Y ⊆ go δ ((X\Y).erase x) u := by
        intro a ma
        obtain ⟨g,n⟩ := mem_sdiff.mp ma
        obtain ⟨b,mb,rfl⟩ := mem_go.mp g
        have ne : b ≠ x := by rintro rfl; exact n here
        exact run_mem (mem_erase.mpr ⟨ne,mem_sdiff.mpr
          ⟨mb,fun k ↦ n (clY.run u k)⟩⟩) _ _
      have small := (card_le_card z).trans (go_le ..)
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨mx,ny⟩)] at small
      obtain ⟨t,d,k⟩ := ih _ ((go_mono δ inc u).trans (clS.words u)) (by omega)
      exact ⟨u++t, by rw [List.length_append,Nat.succ_mul]; omega,by rwa [go_append]⟩
  exact aux _ S (Subset.refl _) (card_sdiff_of_subset sub).le

theorem split_region (cl : Closed δ S) (bad : ¬ Inside δ S) :
    ∃ C F : Finset Q, C ⊆ S ∧ F ⊆ S ∧ Closed δ C ∧ Closed δ F ∧ Disjoint C F ∧
      C.card < S.card ∧ F.card < S.card ∧
      ∃ w : List A, w.length ≤ (S.card - (C.card+F.card))*Fintype.card Q ∧
        go δ S w ⊆ C ∪ F := by
  classical
  unfold Inside at bad
  push Not at bad
  obtain ⟨x,mx,y,my,no⟩ := bad
  let C := forward δ {x}
  let F := S.filter fun z ↦ ∀ w, run δ w z ∉ C
  have sc : C ⊆ S := by
    intro _ a
    obtain ⟨v,e⟩ := mem_forward.mp a
    exact cl.words v (go_mono δ (singleton_subset_iff.mpr mx) _ e)
  have sf : F ⊆ S := filter_subset _ _
  have cc : Closed δ C := closed_forward δ {x}
  have cf : Closed δ F := by
    apply by_words
    intro a ma w
    obtain ⟨b,g⟩ := mem_filter.mp ma
    refine mem_filter.mpr ⟨cl.run w b,?_⟩
    intro v
    simpa only [run_cat,Function.comp_apply] using g (w++v)
  have dis : Disjoint C F := by
    apply disjoint_left.mpr
    intro z zc zf
    exact (mem_filter.mp zf).2 [] zc
  have c : C.card < S.card := by
    apply card_lt_card
    refine ⟨sc,fun e ↦ ?_⟩
    obtain ⟨v,p⟩ := mem_forward.mp (e my)
    obtain ⟨a,ma,q⟩ := mem_go.mp p
    rw [mem_singleton.mp ma] at q
    exact no v q
  have f : F.card < S.card := card_lt_card ⟨sf,
    fun e ↦ disjoint_left.mp dis (sub_forward δ {x} (mem_singleton_self _)) (e mx)⟩
  have cu : Closed δ (C ∪ F) := by
    intro a
    rw [image_union]
    exact union_subset_union (cc a) (cf a)
  have reach : ∀ z ∈ S, ∃ v, run δ v z ∈ C ∪ F := by
    intro z mz
    by_cases mem : z ∈ F
    · exact ⟨[],mem_union_right _ mem⟩
    have w : ¬ ∀ v, run δ v z ∉ C := fun t ↦ mem (mem_filter.mpr ⟨mz,t⟩)
    push Not at w
    obtain ⟨v,mv⟩ := w
    exact ⟨v,mem_union_left _ mv⟩
  obtain ⟨w,d,g⟩ := drain cl cu reach (union_subset sc sf)
  rw [card_union_of_disjoint dis] at d
  exact ⟨C,F,sc,sf,cc,cf,dis,c,f,w,d,g⟩

end Cerny110
