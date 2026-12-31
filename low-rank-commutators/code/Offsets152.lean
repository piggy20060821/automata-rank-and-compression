/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Trails152

/-!
# Double counting all relevant times, including those past the first cycle
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Function

open scoped Classical
universe uQ
variable {Q : Type uQ} {p : Q → Q} {x y : Q} {I : Finset (Finset Q)}
    {C R X Y Z P : Finset Q} {D U V : Finset ℕ} {m t s j i k n l L h W K : ℕ}

variable [DecidableEq Q] {b : List ℕ}

def uses (p : Q → Q) (R : Finset Q) (I : Finset (Finset Q)) (b : List ℕ) (y : Q)
    (k t : ℕ) := t ≤ k ∧ p^[k-t] y ∈ R ∧ p^[k-t] y ∉ periodicPts p ∧
      Occurs I (rows p b) t (p^[k-t] y)

def offsets (p : Q → Q) (R : Finset Q) (I : Finset (Finset Q)) (b : List ℕ) (y : Q)
    (n m : ℕ) := (range (2*n)).filter (fun k ↦
      m ≤ ((range (2*n)).filter (uses p R I b y k)).card)

theorem used_size (s : (R.filter (Occurs I (rows p b) t)).card ≤ W) :
    (U.filter (fun k ↦ uses p R I b y k t)).card ≤ W := by
  refine le_trans ?_ s
  apply card_le_card_of_injOn (fun k : ℕ ↦ p^[k-t] y)
  · intro i m
    obtain ⟨_,_,h,_,c⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨h,c⟩
  intro i a j c e
  obtain ⟨_,l,_,h,_⟩ := mem_filter.mp a
  obtain ⟨_,r,_,g,_⟩ := mem_filter.mp c
  have u := path_inj h g e
  omega

theorem offset_size (s : ∀ t < 2*n, (R.filter (Occurs I (rows p b) t)).card ≤ W)
    (many : n ≤ m*L) (pos : 0 < n) (y : Q) :
    (offsets p R I b y n m).card ≤ 2*W*L := by
  let U := offsets p R I b y n m
  have o : U.card*m ≤ (2*n)*W := by
    rw [← smul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=fun k ↦ ((range (2*n)).filter (uses p R I b y k)).card)
      (fun k a ↦ (mem_filter.mp a).2)).trans ?_
    rw [swap_count (uses p R I b y)]
    refine (sum_le_card_nsmul _ _ W ?_).trans (by rw [smul_eq_mul,card_range])
    intro t a
    exact used_size (s t (mem_range.mp a))
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ U.card*(m*L) := Nat.mul_le_mul_left _ many
    _ = U.card*m*L := (Nat.mul_assoc ..).symm
    _ ≤ 2*n*W*L := Nat.mul_le_mul_right L o
    _ = _ := by ring

theorem occ_shift (h : Occurs I (rows p b) t (p^[i] y)) (r : j ≤ i+t) :
    Occurs I (rows p b) j (p^[i+t-j] y) := by
  obtain ⟨C,c,e⟩ := h
  refine ⟨C,c,?_⟩
  simp only [rows,phase,comp_apply,← iterate_add_apply] at e ⊢
  rwa [Nat.add_sub_of_le r,Nat.add_comm i t]

theorem is_offset (h : Occurs I (rows p b) t (p^[i] y)) (l : i < n)
    (e : t ≤ n) (a : m ≤ (marks p R y i).card) :
    i+t ∈ offsets p R I b y n m := by
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),a.trans ?_⟩
  apply card_le_card_of_injOn (fun j : ℕ ↦ i+t-j)
  · intro j c
    obtain ⟨r,v,u⟩ := mem_filter.mp c
    have o := mem_range.mp r
    have d : i+t-j ≤ i+t := by omega
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),d,?_⟩
    have y' := occ_shift h d
    rw [show i+t-(i+t-j) = j by omega] at y' ⊢
    exact ⟨v,u,y'⟩
  intro j u k v eq
  have g := mem_range.mp (mem_filter.mp u).1
  have f := mem_range.mp (mem_filter.mp v).1
  dsimp at eq
  omega

#print axioms offset_size
#print axioms is_offset

end Cerny152
