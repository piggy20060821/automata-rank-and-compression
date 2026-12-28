/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Factor151

/-!
# Physical class size controlled by a short forward ball in the quotient
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q I : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
    {δ : A → Q → Q} {τ : A → I → I} {π : Q → I} {x y : Q}
    {u v w : List A} {a : A} {n m k h d H L B J K D T G N U V M j s t r : ℕ}


def cell (π : Q → I) (i : I) := univ.filter (fun x ↦ π x = i)

omit [DecidableEq Q] [Fintype I] in
theorem in_cell {i : I} : x ∈ cell π i ↔ π x = i := by simp [cell]

theorem Loss.part (e : Loss δ d) (S : Finset Q) (w : List A) :
    S.card ≤ (go δ S w).card + d*w.length := by
  induction w generalizing S with
  | nil => simp
  | cons a w ih =>
    have b := e a
    have c := restrict_size δ [a] S
    have j := card_le_univ S
    have f := ih (go δ S [a])
    rw [← go_append] at f
    rw [List.length_cons,Nat.mul_succ]
    simp only [List.singleton_append] at f
    omega

omit [Fintype Q] [DecidableEq Q] in
theorem ball_count (h : TransitiveAction τ) (i : I) (big : t ≤ Fintype.card I) :
    t ≤ (ball τ {i} t).card := by
  by_cases edge : ∃ w : List A, ¬ go τ {i} w ⊆ ball τ {i} t
  · exact (Nat.le_add_left ..).trans (ball_growth edge)
  have all : univ ⊆ ball τ {i} t := by
    intro j _
    obtain ⟨v,rfl⟩ := h i j
    exact (not_not.mp (fun f ↦ edge ⟨v,f⟩) : go τ {i} v ⊆ ball τ {i} t)
      (run_mem (mem_singleton_self i) _ _)
  rw [← card_univ] at big
  exact big.trans (card_le_card all)

theorem Factor.cell_size (p : Factor δ τ π) (e : Loss δ d) (sc : TransitiveAction δ)
    (big : t ≤ Fintype.card I) (i : I) :
    t*((cell π i).card-d*t) ≤ Fintype.card Q := by
  let R := ball τ {i} t
  have each : ∀ j ∈ R, (cell π i).card-d*t ≤ (cell π j).card := by
    intro j h
    obtain ⟨v,c,rfl⟩ := ball_point.mp h
    have sub : go δ (cell π i) v ⊆ cell π (run τ v i) := by
      intro x l
      obtain ⟨y,b,rfl⟩ := mem_go.mp l
      rw [in_cell,p.word,in_cell.mp b]
    exact Nat.sub_le_iff_le_add.mpr
      ((e.part _ v).trans (Nat.add_le_add (card_le_card sub) (Nat.mul_le_mul_left d c)))
  have u : R.card*((cell π i).card-d*t) ≤ ∑ j ∈ R, (cell π j).card := by
    simpa using sum_le_sum (s:=R) (f:=fun _ ↦ (cell π i).card-d*t)
      (g:=fun j ↦ (cell π j).card) each
  unfold cell at u
  rw [sum_card_fiberwise_eq_card_filter] at u
  exact (Nat.mul_le_mul_right _ (ball_count (p.connected sc) _ big)).trans
    (u.trans (card_le_univ _))

theorem Factor.cap (p : Factor δ τ π) (e : Loss δ d) (sc : TransitiveAction δ)
    (big : 4*s ≤ Fintype.card I)
    (n : 4*s*(d*(4*s)) ≤ Fintype.card Q) (i : I) :
    2*s*(cell π i).card ≤ Fintype.card Q := by
  have l := p.cell_size e sc big i
  rw [Nat.mul_sub,Nat.mul_assoc 4 s] at l
  rw [Nat.mul_assoc]
  omega

#print axioms Factor.cap

end Cerny151
