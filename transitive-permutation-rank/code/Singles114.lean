/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Count114
public import Holes106

/-!
# Whole-state degrees and those coming from singleton source fibres
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

open Cerny106

def singles (δ : A → Q → Q) (v : List A) :=
  univ \ heavy univ (run δ v)

theorem source_count (δ : A → Q → Q) (v : List A) :
    (univ \ singles δ v).card ≤ 2*(Fintype.card Q-(out δ v).card) := by
  simpa [singles,out,go] using heavy_count univ (run δ v)

theorem source_unique (a : x ∈ singles δ v) (b : run δ v y = run δ v x) : y = x :=
  by_contra fun ne ↦ (mem_sdiff.mp a).2
    (mem_heavy.mpr ⟨mem_univ _,y,mem_univ _,ne,b⟩)

theorem marked_miss (a : ¬singles δ v ⊆ out δ w) :
    (out δ (w++v)).card < (out δ v).card := by
  obtain ⟨x,hx,no⟩ := not_subset.mp a
  rw [out_append]
  refine card_lt_card ⟨go_sub ..,fun sub ↦ ?_⟩
  obtain ⟨y,my,eq⟩ := mem_go.mp (sub (run_mem (mem_univ x) δ v))
  exact no (source_unique hx eq ▸ my)

theorem missing_sources (δ : A → Q → Q) (v : List A) (U : Finset Q) :
    (singles δ v \ U).card + (go δ U v).card ≤ (out δ v).card := by
  let f := run δ v
  have incl : (singles δ v \ U).image f ⊆ out δ v \ go δ U v := by
    intro z mz
    obtain ⟨x,mx,rfl⟩ := mem_image.mp mz
    obtain ⟨h,n⟩ := mem_sdiff.mp mx
    refine mem_sdiff.mpr ⟨run_mem (mem_univ _) ..,?_⟩
    intro hit
    obtain ⟨y,my,eq⟩ := mem_go.mp hit
    exact n (source_unique h eq ▸ my)
  have inj : Set.InjOn f ↑(singles δ v \ U) :=
    fun _ _ _ m eq ↦ source_unique (mem_sdiff.mp m).1 eq
  have q := card_le_card incl
  rw [card_image_iff.mpr inj] at q
  have := card_sdiff_add_card_eq_card (go_sub δ U v)
  omega

omit [Fintype Q] in
private theorem compare {N : Finset Q} (sub : N ⊆ Y) (U : Finset Q) :
    N.card ≤ (N ∩ U).card + (Y \ U).card := by
  have f : N \ U ⊆ Y \ U :=
    fun _ m ↦ mem_sdiff.mpr ⟨sub (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩
  have := card_le_card f
  have := card_sdiff_add_card_inter N U
  omega

theorem Stable.degrees (P : Stable δ v e) (size : 0 < Fintype.card Q) (x : Q)
    (delay : s + Fintype.card Q ≤ t) :
    (near δ univ s x).card ≤ peak δ (out δ v) t + e + (Fintype.card Q - (out δ v).card) ∧
    (near δ (singles δ v) s x).card ≤ peak δ (out δ v) t + e := by
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp size
  let Y := out δ v
  have yp : run δ v p ∈ Y := run_mem (mem_univ _) ..
  obtain ⟨u,du,ux⟩ := P.sc.short (run δ v p) x
  let U := go δ Y u
  have hit (F : Finset Q) : (near δ F s x ∩ U).card ≤ peak δ Y t := by
    refine le_trans ?_ (card_near yp δ t)
    apply card_le_card_of_surjOn (run δ u)
    intro z mz
    obtain ⟨m,h⟩ := mem_inter.mp mz
    obtain ⟨q,mq,rfl⟩ := mem_go.mp h
    have a := (mem_near.mp m).2
    rw [← ux] at a
    exact ⟨q,mem_near.mpr ⟨mq,a.before (by omega)⟩,rfl⟩
  have r : Y.card ≤ (go δ U v).card+e := by
    have k := P.rank (v++u++v) (by simp only [List.length_append]; omega)
    rwa [out_append,out_append] at k
  have a := go_le δ U v
  have c := missing_sources δ v U
  have cap := card_sdiff_add_card_eq_card (subset_univ U)
  rw [card_univ] at cap
  have first := compare (near_sub δ univ s x) U
  have second := compare (near_sub δ (singles δ v) s x) U
  have u1 := hit univ
  have u2 := hit (singles δ v)
  unfold Y at r u1 u2
  omega

private theorem links_split (δ : A → Q → Q) (s : ℕ) (U : Finset Q) :
    links δ s univ univ ≤ links δ s univ U + links δ s (univ \ U) univ := by
  rw [links_symm δ s univ U]
  exact le_of_eq (by
    unfold links
    rw [add_comm, sum_sdiff (subset_univ U)])

omit [Fintype Q] [DecidableEq Q] in
private theorem links_le (f : ∀ x, (near δ U s x).card ≤ m) (V : Finset Q) :
    links δ s V U ≤ V.card*m := by
  simpa only [links,nsmul_eq_mul,Nat.cast_id] using sum_le_card_nsmul V (fun x ↦ (near δ U s x).card)
    m (fun x _ ↦ f x)

theorem Stable.whole_volume (P : Stable δ v e) (size : 0 < Fintype.card Q)
    (delay : s + Fintype.card Q ≤ t) (small : peak δ (out δ v) t ≤ 3*k)
    (ok : e+1 ≤ k) :
    links δ s univ univ ≤
      2*(Fintype.card Q-(out δ v).card)^2 + 12*k*Fintype.card Q := by
  have light := links_le (fun x ↦ (P.degrees size x delay).2) univ
  rw [card_univ] at light
  let C := Fintype.card Q-(out δ v).card
  have both := (links_le (fun x ↦ (P.degrees size x delay).1) _).trans
    (Nat.mul_le_mul_right _ (source_count δ v))
  apply (links_split δ s (singles δ v)).trans
  apply (Nat.add_le_add light both).trans
  have h : C ≤ Fintype.card Q := Nat.sub_le ..
  have a := Nat.mul_le_mul_left (Fintype.card Q) (show peak δ (out δ v) t + e ≤ 4*k by omega)
  have b := Nat.mul_le_mul h (show peak δ (out δ v) t + e ≤ 4*k by omega)
  unfold C at b
  nlinarith

theorem last_calm (δ : A → Q → Q) (v : List A) (enough : Fintype.card Q ≤ j*(e+1))
    (long : width Q v * (j+1) < L) :
    ∃ t < L, Calm δ v e t ∧ L ≤ t+1+width Q v*(j+1) := by
  let H := (range L).filter (Calm δ v e)
  have count : H.card + ((range L).filter fun t ↦ ¬Calm δ v e t).card = L :=
    (card_filter_add_card_filter_not _).trans (card_range _)
  have lose := calm_exceptions δ v enough L
  have ne := card_pos.mp (show 0 < H.card by omega)
  let t := H.max' ne
  obtain ⟨m,c⟩ := mem_filter.mp (H.max'_mem ne)
  have sub : H ⊆ range (t+1) := fun i mi ↦ mem_range.mpr (Nat.lt_succ_of_le (le_max' H i mi))
  have h := card_le_card sub
  rw [card_range] at h
  exact ⟨t,mem_range.mp m,c,by omega⟩

/-- Large live sets satisfy the corank-squared compression cap. -/
theorem Stable.cap (P : Stable δ v e) (G : Trail δ b L T' E)
    (sz : 0 < Fintype.card Q) (enough : Fintype.card Q ≤ j*(e+1))
    (error : (e+1)*Fintype.card Q ≤ k*k) (ok : e+1 ≤ k)
    (large : (out δ v).card + 2*k ≤ 2*b) :
    L ≤ (Fintype.card Q-(out δ v).card)^2 + 6*k*Fintype.card Q +
      Fintype.card Q + 1 + width Q v * (j+1) := by
  by_cases lo : L ≤ width Q v*(j+1)
  · omega
  obtain ⟨t,tl,time,q⟩ := last_calm δ v enough (lt_of_not_ge lo)
  have small := P.small_peak (G.hard _ tl) time (by omega) error
    (by rw [G.size _ tl]; exact large)
  let s := t - Fintype.card Q
  have delay : s + Fintype.card Q ≤ t := by
    have l := time.1
    unfold width at l
    omega
  have total := P.whole_volume sz delay small ok
  have z := G.both (t:=s) (J:=range s) (by omega) (Subset.refl _) univ
  have b : ((range s).filter (fun i ↦ E i ⊆ univ)).card = s := by simp
  rw [b] at z
  rw [show 12*k*Fintype.card Q = 2*(6*k*Fintype.card Q) by ring] at total
  have lim := z.trans total
  unfold s at lim
  omega

#print axioms Stable.cap

end Cerny114
