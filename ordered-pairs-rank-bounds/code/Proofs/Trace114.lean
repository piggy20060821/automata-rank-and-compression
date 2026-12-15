/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Frankl114

/-!
# Reading the witnesses of a shortest compression in order of remaining time
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

/-- At time t there are t+1 letters left. -/
structure Trail (δ : A → Q → Q) (b L : ℕ) (T E : ℕ → Finset Q) : Prop where
  size : ∀ t < L, (T t).card = b
  hard : ∀ t < L, Hard δ (T t) t
  pair : ∀ t < L, (E t).card = 2
  live : ∀ t < L, E t ⊆ T t
  meet : ∀ t < L, ∀ x ∈ E t, ∀ y ∈ E t, MeetBy δ (t+1) x y

theorem trail_exists (drop : ∃ w, (go δ X w).card < X.card) :
    ∃ w : List A, (go δ X w).card < X.card ∧
      ∃ T E : ℕ → Finset Q, Trail δ X.card w.length T E := by
  classical
  have len : ∃ L, ∃ w : List A, w.length = L ∧ (go δ X w).card < X.card := by
    obtain ⟨w,hw⟩ := drop
    exact ⟨w.length,w,rfl,hw⟩
  obtain ⟨w,l,a⟩ := Nat.find_spec len
  have short (u : List A) (lt : u.length < w.length) : (go δ X u).card = X.card :=
    (go_le ..).antisymm (le_of_not_gt fun e ↦
      Nat.find_min len (lt.trans_eq l) ⟨u,rfl,e⟩)
  let p := fun t ↦ w.take (w.length - (t+1))
  let T := fun t ↦ go δ X (p t)
  have cost (t : ℕ) (h : t < w.length) : (p t).length + (t+1) = w.length := by
    simp only [p,List.length_take]; omega
  have size (t : ℕ) (h : t < w.length) : (T t).card = X.card :=
    short _ (by have := cost t h; omega)
  have hb (t : ℕ) (h : t < w.length) : Hard δ (T t) t := by
    rw [hard_iff]
    intro z hz
    rw [size t h,show T t = go δ X (p t) from rfl,← go_append]
    apply short
    rw [List.length_append]
    have := cost t h
    omega
  have pick (t : ℕ) (h : t < w.length) :
      ∃ E : Finset Q, E.card=2 ∧ E ⊆ T t ∧
        ∀ x ∈ E, ∀ y ∈ E, MeetBy δ (t+1) x y := by
    let q := w.drop (w.length-(t+1))
    have same : go δ (T t) q = go δ X w := by
      simp only [T,p,q,← go_append,List.take_append_drop]
    have loss : (go δ (T t) q).card < (T t).card := by rwa [same,size t h]
    obtain ⟨x,hx,y,hy,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to loss
      (f:=run δ q) (fun _ m ↦ run_mem m ..)
    have c : MeetBy δ (t+1) x y :=
      ⟨q,by simp only [q,List.length_drop]; omega,e⟩
    refine ⟨{x,y},card_pair ne,insert_subset hx (singleton_subset_iff.mpr hy),?_⟩
    intro r mr s ms
    simp only [mem_insert,mem_singleton] at mr ms
    rcases mr with rfl|rfl <;> rcases ms with rfl|rfl <;> first | exact identical .. | exact c | exact c.swap
  choose! E pe le me using pick
  exact ⟨w,a,T,E,size,hb,pe,le,me⟩

variable {T E : ℕ → Finset Q}

theorem Trail.fresh (G : Trail δ b L T E) (ij : i < j) (jl : j < L) :
    ¬E i ⊆ T j := by
  have il := ij.trans jl
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (G.pair i il)
  have mx : x ∈ E i := by rw [eq]; simp
  have my : y ∈ E i := by rw [eq]; simp
  intro s
  exact ne (G.hard _ jl (s mx) (s my) ((G.meet _ il x mx y my).extend ij))

theorem Trail.simple (G : Trail δ b L T E) (il : i < L) (jl : j < L)
    (a : E i = E j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (G.fresh lt jl (by rw [a]; exact G.live j jl)).elim
  · exact eq
  exact (G.fresh lt il (by rw [← a]; exact G.live i il)).elim

variable [Fintype Q]

theorem Trail.discount (G : Trail δ b L T E) (large : 2 ≤ b)
    (yr : b ≤ Y.card) :
    L+(Y.card-b+2).choose 2 ≤ (Fintype.card Q-b+2).choose 2 +
      ((range L).filter fun t ↦ E t ⊆ Y).card := by
  let I := (range L).filter fun t ↦ ¬E t ⊆ Y
  have il (i : ℕ) (m : i ∈ I) : i<L := mem_range.mp (mem_filter.mp m).1
  have bound := reserved (I:=I) (T:=T) (E:=E) large yr
    (fun i mi ↦ G.size i (il i mi)) (fun i mi ↦ G.pair i (il i mi))
    (fun i mi ↦ G.live i (il i mi)) (fun i mi ↦ (mem_filter.mp mi).2)
    (fun _ _ j mj ij ↦ G.fresh ij (il j mj))
  have c : ((range L).filter fun t ↦ E t ⊆ Y).card + I.card = L :=
    (card_filter_add_card_filter_not _).trans (card_range _)
  omega

theorem Trail.standard (G : Trail δ b L T E) (large : 2 ≤ b)
     :
    L ≤ (Fintype.card Q-b+2).choose 2 := by
  by_cases emp : L=0
  · omega
  let Y := T (L-1)
  have size : Y.card=b := G.size _ (by omega)
  have disc := G.discount large size.ge
  have only : ((range L).filter fun t ↦ E t ⊆ Y).card ≤ 1 := by
    apply card_le_one.mpr
    have eq (j : ℕ) (hj : j ∈ (range L).filter fun t ↦ E t ⊆ Y) : j = L-1 := by
      have a := mem_range.mp (mem_filter.mp hj).1
      have miss : ¬ j < L-1 := fun h ↦ G.fresh (i:=j) (j:=L-1) h (by omega) (mem_filter.mp hj).2
      omega
    exact fun i mi j mj ↦ (eq _ mi).trans (eq _ mj).symm
  rw [size,Nat.sub_self,zero_add,Nat.choose_self] at disc
  omega
#print axioms Trail.discount

end Cerny114
