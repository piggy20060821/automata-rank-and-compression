/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Tests149

/-!
# A new source at every repeated visit to a required set
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X S F : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ}
    {I U : Type*} [Fintype I] [Fintype U] {p : I → ℝ} {q : U → ℝ}
    {W : I → List A} {V : U → List A}

def Required (δ : A → Q → Q) (S : Finset Q) (J : ℕ) :=
  ∀ u : List A, u.length ≤ J → ∃ x, run δ u x ∈ S

def collapse (δ : A → Q → Q) (v : List A) (S : Finset Q) (y : Q) :=
  ∀ x ∈ S, run δ v x = y

def pull (δ : A → Q → Q) (v : List A) (y : Q) := sources δ univ v {y}

theorem in_pull : x ∈ pull δ v y ↔ run δ v x = y := by
  simp [pull,mem_sources]

theorem sources_pull (δ : A → Q → Q) (X : Finset Q) (u v : List A) (y : Q) :
    sources δ X u (pull δ v y) = sources δ X (u++v) {y} := by
  ext x
  simp only [mem_sources,in_pull,mem_singleton,run_cat,Function.comp_apply]

omit [Fintype Q] in
theorem hard_upper (a : Hard δ X H) (time : v.length ≤ H) (x : Q) :
    (sources δ X v {x}).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨pX,s⟩ := mem_sources.mp hp
  obtain ⟨qX,t⟩ := mem_sources.mp hq
  exact a pX qX ⟨v,time,(mem_singleton.mp s).trans (mem_singleton.mp t).symm⟩

/-- The previous fibre is preserved and the point encountered at this
visit is a genuinely new contributor to the final output. -/
theorem gain_one (req : Required δ S J) (time : u.length ≤ J)
    (away : x ∉ S) (col : collapse δ v S (run δ v x)) :
    (pull δ u x).card + 1 ≤ (pull δ (u++v) (run δ v x)).card := by
  obtain ⟨z,h⟩ := req u time
  have no : z ∉ pull δ u x := fun m ↦ away ((in_pull.mp m) ▸ h)
  rw [← card_insert_of_notMem no]
  apply card_le_card
  intro t ht
  rw [in_pull,run_cat,Function.comp_apply]
  rcases mem_insert.mp ht with rfl|m
  · exact col _ h
  rw [in_pull.mp m]

def copies (v : List A) : ℕ → List A
  | 0 => []
  | k+1 => copies v k ++ v

theorem copies_length (v : List A) (k : ℕ) : (copies v k).length = k*v.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies,List.length_append,ih,Nat.succ_mul]

theorem repeated (req : Required δ S J) (away : x ∉ S)
    (col : collapse δ v S x) (loop : run δ v x = x)
    (time : u.length + (k-1)*v.length ≤ J) :
    k ≤ (pull δ (u++copies v k) x).card := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have t : u.length + k*v.length ≤ J := time
    have t' : u.length + (k-1)*v.length ≤ J := by
      have := Nat.mul_le_mul_right v.length (Nat.sub_le k 1)
      omega
    have a := gain_one (x:=x) (u:=u++copies v k) (v:=v) req
      (by rwa [List.length_append,copies_length]) away (by rwa [loop])
    rw [loop] at a
    rw [copies,← List.append_assoc]
    exact (Nat.succ_le_succ (ih t')).trans a

#print axioms repeated

end Cerny149
