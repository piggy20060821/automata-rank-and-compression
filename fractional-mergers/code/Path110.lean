/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Selection110

/-!
# A charge to each of the two ends of every step in a shortest merging path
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

/-- A pair has a finite price above s. -/
def Beyond (δ : A → Q → Q) (s : ℕ) :=
  ∃ x y, (∃ v : List A, run δ v x = run δ v y) ∧ ¬ MeetBy δ s x y

omit [DecidableEq Q] in
theorem Beyond.earlier (p : Beyond δ s) (c : t ≤ s) : Beyond δ t := by
  obtain ⟨x,y,l,no⟩ := p
  exact ⟨x,y,l,fun cheap ↦ no (cheap.extend c)⟩

omit [DecidableEq Q] in
theorem Beyond.boundary (p : Beyond δ s) : ∃ x y, MeetBy δ (s+1) x y ∧ ¬ MeetBy δ s x y := by
  by_contra miss
  have l (v : List A) (x y : Q) (f : run δ v x = run δ v y) : MeetBy δ s x y := by
    induction v generalizing x y with
    | nil =>
      change x = y at f
      subst y
      exact identical ..
    | cons a v ih =>
      have q : MeetBy δ s (run δ [a] x) (run δ [a] y) := ih _ _ f
      by_contra no
      exact miss ⟨x,y,q.before (by simp [Nat.add_comm]),no⟩
  obtain ⟨x,y,⟨v,e⟩,k⟩ := p
  exact k (l v x y e)

theorem beyond_hard (h : Hard δ X s) (drop : ∃ v, (go δ X v).card < X.card) :
    Beyond δ s := by
  obtain ⟨v,l⟩ := drop
  obtain ⟨x,mx,y,my,ne,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to l
    (f:=run δ v) (fun _ hx ↦ run_mem hx ..)
  exact ⟨x,y,⟨v,same⟩,fun c ↦ ne (h mx my c)⟩

variable [Fintype Q]

def volume (δ : A → Q → Q) (s : ℕ) :=
  ∑ x, (near δ univ s x).card

omit [DecidableEq Q] in
theorem volume_le (δ : A → Q → Q) (s : ℕ) :
    volume δ s ≤ Fintype.card Q * peak δ univ s := by
  have l := sum_le_card_nsmul (univ : Finset Q) (fun x ↦ (near δ univ s x).card)
    (peak δ univ s) (fun _ mx ↦ card_near mx ..)
  simpa only [volume,nsmul_eq_mul,card_univ,Nat.cast_id] using l

theorem Beyond.twice (p : Beyond δ s) :
    volume δ s + 2 ≤ volume δ (s+1) := by
  obtain ⟨x,y,new,no⟩ := p.boundary
  have ne : x ≠ y := by rintro rfl; exact no (identical ..)
  let g := fun x ↦ (near δ univ s x).card
  let f := fun x ↦ (near δ univ (s+1) x).card
  let d := fun x ↦ f x - g x
  have step (x : Q) : g x ≤ f x := card_le_card (near_mono _ _ _ (by omega))
  have gain (a c : Q) (k : MeetBy δ (s+1) a c) (l : ¬ MeetBy δ s a c) : 1 ≤ d a := by
    have m : g a < f a := card_lt_card ⟨near_mono _ _ _ (by omega),
      fun eq ↦ l (mem_near.mp (eq (mem_near.mpr ⟨mem_univ _,k⟩))).2⟩
    dsimp [d]; omega
  have l : 2 ≤ ∑ x, d x := by
    apply le_trans _ (sum_le_sum_of_subset (f:=d) (subset_univ {x,y}))
    rw [sum_pair ne]
    exact Nat.add_le_add (gain x y new no) (gain y x new.swap fun k ↦ no k.swap)
  change ∑ x, g x + 2 ≤ ∑ x, f x
  have eq : ∑ x, g x + ∑ x, d x = ∑ x, f x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ Nat.add_sub_of_le (step x)
  omega

theorem Beyond.size (p : Beyond δ s) :
    Fintype.card Q + 2*(s+1) ≤ volume δ (s+1) := by
  induction s with
  | zero =>
    have l : Fintype.card Q ≤ volume δ 0 := by
      have i : ∑ _ : Q, (1:ℕ) ≤ volume δ 0 :=
        sum_le_sum fun _ m ↦ card_pos.mpr ⟨_,self_near m ..⟩
      simpa using i
    have k := p.twice
    omega
  | succ s ih =>
    have l := ih (p.earlier (by omega))
    have k := p.twice
    omega

theorem Beyond.peak (p : Beyond δ s) :
    Fintype.card Q + 2*(s+1) ≤ Fintype.card Q * Cerny110.peak δ univ (s+1) :=
  p.size.trans (volume_le ..)

theorem Beyond.limit (p : Beyond δ s) :
    Fintype.card Q + 2*(s+1) ≤ Fintype.card Q * Fintype.card Q := by
  apply p.peak.trans
  apply Nat.mul_le_mul_left
  simpa only [card_univ] using peak_cap δ univ (s+1)

end Cerny110
