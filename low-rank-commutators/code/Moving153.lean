/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Path153

/-!
# Counting first appearances at all depths along a common trajectory
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}
    {Exc : (Q → Q) → Finset Q} {A₀ : Finset ℕ}


def charges (δ : A → Q → Q) (S R : Finset Q) (H : ℕ)
    (w : List A) (Exc : (Q → Q) → Finset Q) (i h : ℕ) :=
  (Exc (along δ w (i+1))).filter fun x ↦
    NewAt δ S R H w (i+1) (h+1) x ∧ ¬NewAt δ S R H w i (h+1) x

def billAt (δ : A → Q → Q) (S R : Finset Q) (H : ℕ)
    (w : List A) (Exc : (Q → Q) → Finset Q) (h : ℕ) :=
  (range w.length).biUnion fun i ↦ charges δ S R H w Exc i h

theorem disjoint_costs (iw : i < w.length) (A₀ : Finset ℕ) (H : ℕ)
    (Exc : (Q → Q) → Finset Q) :
    ∑ h ∈ A₀, (charges δ S R H w Exc i h).card ≤ (Exc (along δ w (i+1))).card := by
  have dis : (↑A₀ : Set ℕ).PairwiseDisjoint (charges δ S R H w Exc i) := by
    apply pairwiseDisjoint_iff.mpr
    intro j _ k _ m
    obtain ⟨x,a⟩ := m
    obtain ⟨p,q⟩ := mem_inter.mp a
    obtain ⟨_,c,d⟩ := mem_filter.mp p
    obtain ⟨_,u,v⟩ := mem_filter.mp q
    rcases lt_trichotomy j k with h|h|h
    · exact (v (c.moves iw (by omega))).elim
    · exact h
    exact (d (u.moves iw (by omega))).elim
  rw [← card_biUnion dis]
  apply card_le_card
  exact biUnion_subset.mpr fun _ _ ↦ filter_subset ..

theorem total_bill (guide : Guide δ S R Z l H G Dct Exc)
    (w : List A) (A₀ : Finset ℕ) :
    ∑ h ∈ A₀, (billAt δ S R H w Exc h).card ≤ w.length * G := by
  calc
    _ ≤ ∑ h ∈ A₀, ∑ i ∈ range w.length, (charges δ S R H w Exc i h).card :=
      sum_le_sum fun _ _ ↦ card_biUnion_le
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_card_nsmul (range w.length)
        (fun i ↦ ∑ h ∈ A₀, (charges δ S R H w Exc i h).card) G
        (fun _ m ↦ (disjoint_costs (mem_range.mp m) A₀ H Exc).trans (guide.few _))

theorem good_depth (guide : Guide δ S R Z l H G Dct Exc)
    (many : l + Dct.card + (m+1) ≤ H)
    (cost : w.length * G ≤ (m+1)*k) :
    ∃ h, l ≤ h ∧ h+1 ≤ H ∧ Flat δ S Dct h ∧
      (billAt δ S R H w Exc h).card ≤ k := by
  let A₀ := (Ico l (l+(H-l))).filter (Flat δ S Dct)
  have z := flats δ S Dct l (H-l)
  have b : m+1 ≤ A₀.card := by unfold A₀; omega
  have a : ∑ h ∈ A₀, (billAt δ S R H w Exc h).card ≤ ∑ _ ∈ A₀, k := by
    simpa using (total_bill guide w A₀).trans (cost.trans (Nat.mul_le_mul_right k b))
  obtain ⟨h,i,d⟩ := exists_le_of_sum_le (card_pos.mp (by omega : 0 < A₀.card)) a
  obtain ⟨p,e⟩ := mem_filter.mp i
  obtain ⟨j,g⟩ := mem_Ico.mp p
  exact ⟨h,j,by omega,e,d⟩

#print axioms good_depth


def Before (δ : A → Q → Q) (S R : Finset Q) (Z : Q → Finset Q)
    (w : List A) (q h : ℕ) := ∀ i < q, SoundAt δ S R Z (along δ w i) h

theorem cover_bill (guide : Guide δ S R Z l H G Dct Exc)
    (p : l ≤ h) (u : h+1 ≤ H) (f : Flat δ S Dct h)
    (prev : Before δ S R Z w q (h+1)) (wq : q ≤ w.length)
    (iq : i < q) (a : NewAt δ S R H w i (h+1) x) :
    x ∈ billAt δ S R H w Exc h := by
  induction i with
  | zero =>
    obtain ⟨T,t,b,_⟩ := a
    exact (b (t.zero u)).elim
  | succ i ih =>
    by_cases z : NewAt δ S R H w i (h+1) x
    · exact ih (by omega) z
    have iw : i < w.length := by omega
    apply mem_biUnion.mpr
    refine ⟨i,mem_range.mpr iw,mem_filter.mpr ⟨?_,a,z⟩⟩
    by_contra b
    obtain ⟨T,t,n,j⟩ := a
    have ok := prev _ iq
    have m : T.image (along δ w (i+1)) ∈ Dct := by
      obtain ⟨C,d,rfl⟩ := t
      exact guide.names (by omega) u ok d x j b
    exact z ⟨T,(listed_old f ok t m).left iw,n,j⟩

theorem funded (guide : Guide δ S R Z l H G Dct Exc)
    (p : l ≤ h) (u : h+1 ≤ H) (f : Flat δ S Dct h)
    (prev : Before δ S R Z w q (h+1)) (wq : q ≤ w.length)
    (pay : ∀ x ∈ billAt δ S R H w Exc h, Fixed ℋ Y x)
    (iq : i < q) (a : Old δ S R (along δ w i) (h+1) X)
    (n : ¬Original δ S R H X) :
    ∀ x ∈ X, Fixed ℋ Y x :=
  fun x m ↦ pay x (cover_bill guide p u f prev wq iq ⟨X,a,n,m⟩)

#print axioms funded

end Cerny153
