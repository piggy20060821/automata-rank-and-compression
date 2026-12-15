/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Eliminate113

/-!
# An ordered cover by short images and the corresponding sum of prefix prices
-/

@[expose] public section

noncomputable section

namespace Cerny113

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

open Cerny110 Cerny111 Cerny112

variable {g : Q → Q} {I : Q → Finset Q} {F' : Q → List A} {L W H' : ℕ}

def piece (g : Q → Q) (i : Q) := univ.filter fun x ↦ g x = i

theorem mem_piece {i : Q} : x ∈ piece g i ↔ g x = i := by simp [piece]

theorem piece_sum (g : Q → Q) (X : Finset Q) :
    ∑ i, (piece g i ∩ X).card = X.card := by
  have eq (i : Q) : piece g i ∩ X = X.filter (fun y ↦ g y = i) := by
    ext; simp [piece,and_comm]
  simp_rw [eq]
  simpa using sum_card_fiberwise_eq_card_filter X univ g

theorem total_pieces (g : Q → Q) :
    ∑ i, (piece g i).card = Fintype.card Q := by simpa using piece_sum g univ

/-- Assign each state to the first set containing it. Mutual membership
then forces two points to have the same first set. -/
theorem ordered (cover : ∀ x, x ∈ I x) :
    ∃ g : Q → Q, (∀ i, piece g i ⊆ I i) ∧
      ∀ x y, y ∈ I (g x) → x ∈ I (g y) → g x = g y := by
  let e := Fintype.equivFin Q
  have claim (x : Q) : ∃ i, x ∈ I i ∧ ∀ j, x ∈ I j → e i ≤ e j := by
    let U := univ.filter fun i ↦ x ∈ I i
    obtain ⟨i,hi,l⟩ := exists_min_image U e
      ⟨x,mem_filter.mpr ⟨mem_univ _,cover x⟩⟩
    exact ⟨i,(mem_filter.mp hi).2,fun j h ↦ l _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  choose g inside first using claim
  refine ⟨g,?_,fun x y hy hx ↦ e.injective (le_antisymm (first x _ hx) (first y _ hy))⟩
  intro i x m
  obtain rfl := mem_piece.mp m
  exact inside x

def squares (g : Q → Q) := ∑ i, (piece g i).card * (piece g i).card

theorem same_square (g : Q → Q) :
    (∑ x, ∑ y, if g x = g y then 1 else (0:ℕ)) = squares g := by
  have eq (x : Q) : (∑ y, if g x = g y then 1 else (0:ℕ)) = (piece g (g x)).card := by
    simp only [piece,card_filter]
    exact sum_congr rfl fun y _ ↦ by simp only [eq_comm (a:=g x) (b:=g y)]
  simp_rw [eq]
  rw [← sum_fiberwise univ g (fun x ↦ (piece g (g x)).card)]
  refine sum_congr rfl ?_
  intro i _
  have eq₁ := sum_congr (s₁:=piece g i) (s₂:=piece g i)
    (f:=fun x ↦ (piece g (g x)).card) (g:=fun _ ↦ (piece g i).card) rfl
    (fun x h ↦ by rw [mem_piece.mp h])
  exact eq₁.trans (by simp [smul_eq_mul])

def ask (g : Q → Q) (i : ℕ) := ∑ x, min (piece g x).card i
def reserve (g : Q → Q) (k r a : ℕ) :=
  ∑ i ∈ range a, ask g (r-1-i+k)

theorem ask_mono (g : Q → Q) (h : i ≤ j) : ask g i ≤ ask g j :=
  sum_le_sum fun _ _ ↦ min_le_min le_rfl h

theorem reserve_mono (g : Q → Q) (k r : ℕ) (h : i ≤ j) :
    reserve g k r i ≤ reserve g k r j :=
  sum_le_sum_of_subset (range_mono h)

theorem reserve_gain (g : Q → Q) (k : ℕ) (drop : i+2 ≤ j) :
    reserve g k r i + 2*ask g (r-j+k) ≤ reserve g k r j := by
  apply le_trans _ (reserve_mono g k r drop)
  have h := ask_mono g (show r-j+k ≤ r-1-i+k by omega)
  have l := ask_mono g (show r-j+k ≤ r-1-(i+1)+k by omega)
  unfold reserve
  rw [sum_range_succ _ (i+1),sum_range_succ _ i]
  omega

theorem clipped (sm : b ≤ r) :
    2*(∑ j ∈ range r, min b (j+k)) + b*b + b ≤ 2*(r+k)*b := by
  have h : 2*(∑ j ∈ range b, j) + b*b + b ≤ 2*b*b := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ]
      have e := ih (by omega)
      nlinarith only [e]
  have e : (∑ j ∈ range r, min b j) = (∑ j ∈ range b, j)+(r-b)*b := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le sm
    rw [sum_range_add,Nat.add_sub_cancel_left]
    congr 1
    · exact sum_congr rfl fun _ hj ↦ min_eq_right (mem_range.mp hj).le
    · simp [smul_eq_mul]
  have lo : (∑ j ∈ range r, min b (j+k)) ≤ (∑ j ∈ range r, min b j) + b*k := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le sm
    have a := sum_le_sum (s:=range b) (fun j _ ↦ show min b (j+k) ≤ min b j + k by omega)
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at a
    rw [sum_range_add,sum_range_add (fun i ↦ min b i)]
    have z : (∑ j ∈ range m, min b (b+j+k)) = ∑ j ∈ range m, min b (b+j) :=
      sum_congr rfl fun _ _ ↦ by omega
    omega
  rw [e] at lo
  have c := congrArg (fun i ↦ i*b) (Nat.sub_add_cancel sm)
  linarith only [h,lo,c]

theorem total_price (sm : ∀ i, (piece g i).card ≤ r) :
    2*reserve g k r r + squares g + Fintype.card Q ≤ 2*(r+k)*Fintype.card Q := by
  have h := sum_le_sum (s:=univ) (fun i _ ↦ clipped (k:=k) (sm i))
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    total_pieces,sum_comm] at h
  unfold reserve
  rw [sum_range_reflect (fun i ↦ ask g (i+k)) r]
  exact h

end Cerny113
