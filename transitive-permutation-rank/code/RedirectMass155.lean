/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectWindow155

/-!
# Integer rows with a two-unit capacity

Transport is by actual word matrices, written as sums over fibres. A score maximizer
can be filled by replacing its neighbours with zeros, with a quantitative gain
proportional to the total deficit on the maximizer.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104
open scoped Classical

variable {Q A : Type*} [Fintype Q] {r : Q → ℕ} {X D : Finset Q} {x y : Q}
    {δ : A → Q → Q} {H T p q : ℕ} {u v : List A}

def total (r : Q → ℕ) := ∑ x, r x

variable [DecidableEq Q]

def send (δ : A → Q → Q) (v : List A) (r : Q → ℕ) (y : Q) :=
  ∑ x : Q with run δ v x = y, r x

def Safe (δ : A → Q → Q) (H : ℕ) (r : Q → ℕ) : Prop :=
  ∀ v : List A, v.length ≤ H → ∀ y, send δ v r y ≤ 2

theorem total_send (δ : A → Q → Q) (v : List A) (r : Q → ℕ) :
    total (send δ v r) = total r := sum_fiberwise univ (run δ v) r

theorem send_cat (δ : A → Q → Q) (u v : List A) (r : Q → ℕ) (y : Q) :
    send δ v (send δ u r) y = send δ (u ++ v) r y := by
  unfold send
  simp only [run_cat,Function.comp_apply]
  have e := sum_fiberwise (univ.filter (fun x ↦ run δ v (run δ u x) = y)) (run δ u) r
  rw [← e, sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : run δ v z = y
  · rw [ite_eq_left h,filter_filter]
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a,by rw [b]; exact ⟨h,rfl⟩⟩
    · exact fun i ↦ ⟨i.1,i.2.2⟩
  rw [ite_eq_right h]
  symm
  apply sum_eq_zero
  intro x hx
  obtain ⟨m,n⟩ := mem_filter.mp hx
  exact (h (n ▸ (mem_filter.mp m).2)).elim

theorem Safe.shift (s : Safe δ T r) (b : u.length + H ≤ T) : Safe δ H (send δ u r) := by
  intro v hv y
  rw [send_cat]
  exact s _ (by rw [List.length_append]; omega) _

theorem origin_le (δ : A → Q → Q) (v : List A) (r : Q → ℕ) (x : Q) :
    r x ≤ send δ v r (run δ v x) :=
  single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

theorem Safe.cap (s : Safe δ H r) (x : Q) : r x ≤ 2 :=
  (origin_le δ [] r x).trans (s _ (Nat.zero_le _) _)

theorem Safe.pair (s : Safe δ H r) (m : y ∈ near δ H x) : r x + r y ≤ 2 := by
  obtain ⟨ne,v,b,e⟩ := mem_near.mp m
  have t := s v b (run δ v x)
  rw [← sum_pair ne]
  apply le_trans _ t
  apply sum_le_sum_of_subset
  intro z hz
  rw [mem_filter]
  rcases mem_insert.mp hz with rfl | k
  · exact ⟨mem_univ _,rfl⟩
  rw [mem_singleton.mp k]
  exact ⟨mem_univ _,e.symm⟩

/-- If two maximizer vertices were adjacent, deleting both sides of the internal
edges would strictly improve the score. -/
theorem Best.independent (s : Best (near δ H) univ p q X) (l : p < q) :
    Disjoint X (X.biUnion (near δ H)) := by
  by_contra bad
  rw [disjoint_iff_inter_eq_empty] at bad
  let Z := X ∩ X.biUnion (near δ H)
  have n : 0 < Z.card := card_pos.mpr (nonempty_iff_ne_empty.mpr bad)
  have t := s.cover (Y:=Z) (Z:=Z) inter_subset_right inter_subset_left
    (fun x a y b m ↦ by
      obtain ⟨ne,v,r,e⟩ := mem_near.mp m
      exact mem_inter.mpr ⟨a,mem_biUnion.mpr
        ⟨y,(mem_inter.mp b).1,mem_near.mpr ⟨ne.symm,v,r,e.symm⟩⟩⟩)
  exact (Nat.mul_lt_mul_of_pos_right l n).not_ge t

def paint (X D : Finset Q) (r : Q → ℕ) (x : Q) :=
  if x ∈ X then 2 else if x ∈ D then 0 else r x

/-- Restoring all mandatory places preserves every tested fibre constraint. -/
theorem Safe.paint (s : Safe δ H r) (i : Disjoint X (X.biUnion (near δ H))) :
    Safe δ H (Redirect.paint X (X.biUnion (near δ H)) r) := by
  intro v b y
  by_cases e : ∃ x ∈ X, run δ v x = y
  · obtain ⟨x,m,h⟩ := e
    unfold send
    rw [sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _,h⟩)]
    · simp [Redirect.paint,m]
    intro z hz ne
    have g : z ∈ X.biUnion (near δ H) :=
      mem_biUnion.mpr ⟨x,m,mem_near.mpr ⟨ne.symm,v,b,h.trans (mem_filter.mp hz).2.symm⟩⟩
    have a : z ∉ X := fun t ↦ disjoint_left.mp i t g
    simp [Redirect.paint,a,g]
  apply le_trans _ (s v b y)
  apply sum_le_sum
  intro x hx
  have m : x ∉ X := fun h ↦ e ⟨x,h,(mem_filter.mp hx).2⟩
  simp only [Redirect.paint,ite_eq_right m]
  split <;> omega

omit [Fintype Q] [DecidableEq Q] in
theorem levels {Y : Finset Q} {w : Q → ℕ} (c : ∀ x, w x ≤ 2) :
    (∑ x ∈ Y, w x) = (Y.filter (fun x ↦ 1 ≤ w x)).card +
      (Y.filter (fun x ↦ 2 ≤ w x)).card := by
  have e (x : Q) : w x = (if 1 ≤ w x then 1 else 0) + (if 2 ≤ w x then 1 else 0) := by
    have h := c x
    split <;> split <;> omega
  rw [sum_congr rfl (fun x _ ↦ e x),sum_add_distrib,sum_boole,sum_boole]
  rfl

omit [Fintype Q] [DecidableEq Q] in
def loss (X : Finset Q) (r : Q → ℕ) := ∑ x ∈ X, (2 - r x)

theorem Best.cost (b : Best (near δ H) univ p q X) (s : Safe δ H r) :
    q * (∑ y ∈ X.biUnion (near δ H), r y) ≤ p * loss X r := by
  have z (i : ℕ) : q * (((X.biUnion (near δ H)).filter (fun y ↦ i ≤ r y)).card) ≤
      p * ((X.filter (fun x ↦ i ≤ 2-r x)).card) := by
    apply b.cover (filter_subset _ _) (filter_subset _ _)
    intro x hx y hy m
    have a := s.pair m
    have j := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨hx,by omega⟩
  unfold loss
  rw [levels s.cap,levels (w:=fun x ↦ 2-r x) (fun x ↦ Nat.sub_le ..),Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (z 1) (z 2)

theorem balance (i : Disjoint X D) (s : Safe δ H r) :
    total (paint X D r) + (∑ y ∈ D, r y) = total r + loss X r := by
  have e (x : Q) : paint X D r x + (if x ∈ D then r x else 0) =
      r x + (if x ∈ X then 2-r x else 0) := by
    have h := s.cap x
    by_cases m : x ∈ X
    · have j := disjoint_left.mp i m
      simp only [paint,ite_eq_left m,ite_eq_right j]
      omega
    by_cases j : x ∈ D <;> simp [paint,m,j]
  have v := sum_congr (s₁:=univ) rfl (fun x _ ↦ e x)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at v
  simpa [loss,total] using v

theorem Best.gain (b : Best (near δ H) univ p q X) (lt : p < q) (s : Safe δ H r) :
    q * total r + (q-p) * loss X r ≤ q * total (paint X (X.biUnion (near δ H)) r) := by
  have e := congrArg (fun z ↦ q*z) (balance (b.independent lt) s)
  simp only [Nat.mul_add] at e
  have t := b.cost s
  have n := Nat.mul_le_mul_right (loss X r) lt.le
  rw [Nat.sub_mul]
  omega

#print axioms Safe.shift
#print axioms Safe.paint
#print axioms Best.gain

end Cerny155.Redirect
