/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Singles114
public import Moment115

/-!
# Counting the overlaps on a single star
-/

@[expose] public section

noncomputable section

namespace Cerny115

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}
    {I : Finset ℕ} {f : ℕ → Q} {N : ℕ → Finset Q}

/-- One unit of capacity per ordered incidence off the current side.
For those old partners that are on the side, pay a full row. -/
theorem row_sum (old : ∀ i ∈ I, f i ∈ near δ Y t x) (inj : Set.InjOn f ↑I)
    (hits : ∀ i ∈ I, N i ⊆ near δ (Y \ S) t (f i)) :
    volume I N ≤ links δ t (Y \ S) (Y \ S) + (near δ S t x).card * Fintype.card Q := by
  let H := I.filter fun i ↦ f i ∈ S
  let D := I \ H
  have low : H.card ≤ (near δ S t x).card := by
    apply card_le_card_of_injOn f
    · intro i m
      obtain ⟨h,s⟩ := mem_filter.mp m
      exact mem_near.mpr ⟨s,(mem_near.mp (old i h)).2⟩
    exact inj.mono (show (H : Set ℕ) ⊆ ↑I from fun _ m ↦ (mem_filter.mp m).1)
  have paid : (∑ i ∈ H, (N i).card) ≤ (near δ S t x).card * Fintype.card Q := by
    apply le_trans _ (Nat.mul_le_mul_right _ low)
    simpa using sum_le_card_nsmul H (fun i ↦ (N i).card) (Fintype.card Q)
      (fun i _ ↦ card_le_univ _)
  have sub : D.image f ⊆ Y \ S := by
    intro q m
    obtain ⟨i,mi,rfl⟩ := mem_image.mp m
    obtain ⟨a,b⟩ := mem_sdiff.mp mi
    exact mem_sdiff.mpr ⟨(mem_near.mp (old i a)).1,fun h ↦ b (mem_filter.mpr ⟨a,h⟩)⟩
  have cost : (∑ i ∈ D, (N i).card) ≤ links δ t (Y \ S) (Y \ S) := by
    unfold links
    apply le_trans _ (sum_le_sum_of_subset sub)
    rw [sum_image (inj.mono (show (D : Set ℕ) ⊆ ↑I from fun _ m ↦ (mem_sdiff.mp m).1))]
    exact sum_le_sum fun i m ↦ card_le_card (hits _ (mem_sdiff.mp m).1)
  have a := Nat.add_le_add cost paid
  unfold D at a
  rwa [sum_sdiff (show H ⊆ I from filter_subset ..)] at a

/-- Isolate the excess r−2b in the degree budget. -/
theorem row_budget (P : Stable δ v e) (hard : Hard δ X t) (time : Calm δ v e t)
    (mx : x ∈ label δ v X) (my : y ∈ label δ v X) :
    links δ t (out δ v \ label δ v X) (out δ v \ label δ v X)
      + (near δ (label δ v X) t x).card * Fintype.card Q ≤
      ((out δ v).card - 2*X.card)*(near δ (out δ v \ label δ v X) t y).card +
        11*(e+1)*Fintype.card Q := by
  let K := peak δ (out δ v) t
  let z := (out δ v).card - 2*X.card
  have c := links_total (label_sub δ v X) δ t
  have g := P.tally hard time
  have u := Nat.mul_le_mul_right K (show (out δ v).card ≤ z + 2*X.card by unfold z; omega)
  have q := Nat.mul_le_mul_left z (P.cross_one hard time my)
  have d := Nat.mul_le_mul_right (Fintype.card Q) (P.crowd hard time mx)
  have s := Nat.mul_le_mul_right (2*e+1) (show z ≤ Fintype.card Q from
    (Nat.sub_le ..).trans (card_le_univ _))
  dsimp only [K,z] at u q s
  linarith [Nat.zero_le (e*Fintype.card Q),Nat.zero_le (Fintype.card Q),
    Nat.zero_le (links δ t (label δ v X) (label δ v X))]

omit [Fintype Q] in
theorem partner (G : Trail δ b L T' E) (valid : I ⊆ range L)
    (hit : ∀ t ∈ I, x ∈ E t) :
    ∃ f : ℕ → Q, Set.InjOn f ↑I ∧ ∀ t ∈ I, f t ∈ E t ∧ f t ≠ x ∧ E t = {x, f t} := by
  have choose (t : ℕ) (h : t ∈ I) : ∃ y ∈ E t, y ≠ x ∧ E t = {x,y} := by
    obtain ⟨a,c,ne,eq⟩ := card_eq_two.mp (G.pair t (mem_range.mp (valid h)))
    have a' := hit t h
    rw [eq] at a' ⊢
    rcases mem_insert.mp a' with rfl|hz
    · exact ⟨c,by simp,ne.symm,rfl⟩
    rw [mem_singleton] at hz
    exact ⟨a,by simp,hz.symm ▸ ne,by rw [hz,pair_comm]⟩
  let _ : Nonempty Q := ⟨x⟩
  choose! f mf nf ef using choose
  exact ⟨f,fun i m j h eq ↦ G.simple (mem_range.mp (valid m)) (mem_range.mp (valid h))
    (by rw [ef i m,ef j h,eq]),fun i h ↦ ⟨mf _ h,nf _ h,ef _ h⟩⟩

/-- No common side is assumed, even for marks sharing their center. -/
theorem star_moments (P : Stable δ v e) (G : Trail δ b L T' E)
    (valid : I ⊆ range L) (good : ∀ t ∈ I, Calm δ v e t)
    (hit : ∀ t ∈ I, x ∈ E t) (inside : ∀ t ∈ I, E t ⊆ out δ v) :
    ∃ a : ℕ, I.card * I.card ≤ 2*a + (4*e+3)*I.card ∧
      a^2 ≤ (out δ v).card * ((1+2*((out δ v).card-2*b))*a + 22*(e+1)*Fintype.card Q*I.card) := by
  obtain ⟨f,inj,hy⟩ := partner G valid hit
  let Y := out δ v
  let S := fun i ↦ label δ v (T' i)
  let N := fun i ↦ near δ (Y \ S i) i (f i)
  have alive (i : ℕ) (h : i ∈ I) : E i ⊆ S i :=
    fun _ a ↦ label_mem (G.live i (mem_range.mp (valid h)) a) (inside i h a)
  have old (i : ℕ) (j : ℕ) (hj : j ∈ past I i) : f j ∈ near δ Y i x := by
    obtain ⟨a,b⟩ := mem_past.mp hj
    have u := (hy j a).1
    exact mem_near.mpr ⟨inside _ a u,(G.meet j (mem_range.mp (valid a)) x (hit _ a)
      _ u).extend b⟩
  have prev (i : ℕ) : Set.InjOn f ↑(past I i) :=
    inj.mono (fun _ h ↦ (mem_past.mp h).1)
  refine ⟨volume I N,sparse_events (fun i _ ↦ (near_sub ..).trans sdiff_subset) ?_ ?_⟩
  · intro i m
    have low := card_le_card_of_injOn f (s:=past I i) (t:=near δ Y i x)
      (fun a h ↦ old i a h) (prev i)
    exact (low.trans (card_near (inside i m (hit _ m)) δ i)).trans
      (P.cross_one (G.hard i (mem_range.mp (valid m))) (good i m) (alive i m (hy i m).1))
  intro i m
  have hi := mem_range.mp (valid m)
  have cap := row_budget P (G.hard i hi) (good i m) (alive i m (hit i m))
    (alive i m (hy i m).1)
  rw [G.size i hi] at cap
  apply le_trans _ cap
  apply row_sum (N:=fun j ↦ N i ∩ N j) (old i) (prev i)
  intro j mj a ma
  obtain ⟨r,s⟩ := mem_inter.mp ma
  exact mem_near.mpr ⟨(mem_near.mp r).1,(mem_near.mp s).2.extend (mem_past.mp mj).2.le⟩

theorem star (P : Stable δ v e) (G : Trail δ b L T' E)
    (valid : J ⊆ range L) (good : ∀ t ∈ J, Calm δ v e t) (x : Q)
    (small : (1+((out δ v).card-2*b))*(out δ v).card ≤ k*k)
    (cube : (e+1)*Fintype.card Q*Fintype.card Q ≤ k*k*k) (ok : e+1 ≤ k) :
    (incident E J (out δ v) x).card ≤ 10*k := by
  obtain ⟨_,lo,hi⟩ := star_moments P G (I:=incident E J (out δ v) x) (x:=x)
    ((filter_subset ..).trans valid) (fun t m ↦ good _ (mem_filter.mp m).1)
    (fun _ m ↦ (mem_filter.mp m).2.1) (fun _ m ↦ (mem_filter.mp m).2.2)
  exact from_moments lo hi small cube (card_le_univ _) ok

#print axioms star

end Cerny115
