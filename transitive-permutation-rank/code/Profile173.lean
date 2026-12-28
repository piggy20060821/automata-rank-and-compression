/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Nested173

/-!
# The rank profile at two budgets has a quadratic remainder
-/

@[expose] public section

noncomputable section

namespace Cerny173.Scale

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {R X : Finset Q} {p z : List A} {n k L e c U V W T d a : ℕ}
    {ρ γ : ℝ}

theorem has_val (δ : A → Q → Q) (t : ℕ) :
    ∃ k : ℕ, ∃ w : List A, w.length ≤ t ∧ (out δ w).card = k :=
  ⟨_,[],Nat.zero_le _,rfl⟩

/-- The smallest rank attained at a given price. -/
def best (δ : A → Q → Q) (t : ℕ) : ℕ := Nat.find (has_val δ t)

theorem best_attain (δ : A → Q → Q) (t : ℕ) :
    ∃ w : List A, w.length ≤ t ∧ (out δ w).card = best δ t :=
  Nat.find_spec (has_val δ t)

theorem best_le (δ : A → Q → Q) (hp : p.length ≤ T) :
    best δ T ≤ (out δ p).card :=
  Nat.find_min' (has_val δ T) ⟨p,hp,rfl⟩

theorem best_anti (δ : A → Q → Q) : Antitone (best δ) := by
  intro i j h
  obtain ⟨p,hp,r⟩ := best_attain δ i
  rw [← r]
  exact best_le δ (hp.trans h)

theorem best_bound (δ : A → Q → Q) (t : ℕ) : best δ t ≤ Fintype.card Q := by
  obtain ⟨p,_,r⟩ := best_attain δ t
  exact r ▸ card_le_univ (out δ p)

theorem best_pos [Nonempty Q] (δ : A → Q → Q) (t : ℕ) : 0 < best δ t := by
  obtain ⟨p,_,r⟩ := best_attain δ t
  rw [← r]
  obtain ⟨x⟩ := (inferInstance : Nonempty Q)
  exact card_pos.mpr ⟨run δ p x,mem_go.mpr ⟨x,mem_univ _,rfl⟩⟩

private theorem combine_cost {r m x y b : ℕ}
    (xr : x ≤ r) (mr : m ≤ r) (bm : b ≤ m) (my : m ≤ y)
    (ine : m * (r-m) ≤ m * ((r-x)+(m-b)) + 3*((r-m)+(m-b))^2) :
    b * (x+b) ≤ b * (2*y) + 3*(r-b)^2 := by
  rw [show (r-m)+(m-b)=r-b by omega] at ine
  have step : m*(x+b) ≤ m*(2*y)+3*(r-b)^2 := by
    have h := Nat.mul_le_mul_left m my
    have l := Nat.mul_sub m r m
    have j := Nat.mul_sub m r x
    have k := Nat.mul_sub m m b
    have a := Nat.mul_le_mul_left m mr
    have f := Nat.mul_le_mul_left m xr
    have g := Nat.mul_le_mul_left m bm
    rw [Nat.mul_add m (r-x)] at ine
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm m 2]
    rw [Nat.mul_assoc]
    omega
  by_cases s : x+b ≤ 2*y
  · exact (Nat.mul_le_mul_left _ s).trans (Nat.le_add_right ..)
  have h := Nat.mul_le_mul_left (m-b) (le_of_not_ge s)
  rw [Nat.sub_mul,Nat.sub_mul] at h
  have h₁ := Nat.mul_le_mul_right (x+b) bm
  have h₂ := Nat.mul_le_mul_right (2*y) bm
  omega

/-- With the two actual cost bounds, the earlier gap is at most the later one
up to a quadratic error divided by the final rank. -/
theorem profile [Nonempty Q] (sc : TransitiveAction δ)
    (hu : 2*U + 2*(Fintype.card Q)^2 ≤ T)
    (hv : 2*V + 3*U + 2*(Fintype.card Q)^2 ≤ W) :
    best δ W * (best δ T + best δ W) ≤
      best δ W * (2*best δ V) + 3*(best δ U - best δ W)^2 := by
  obtain ⟨p,hp,rp⟩ := best_attain δ U
  obtain ⟨z,hz,rz⟩ := best_attain δ V
  let X := out δ (z++p)
  let R := out δ p
  have sub : X ⊆ R := by
    unfold X R
    rw [out_append]
    exact go_sub ..
  have size : X.card ≤ best δ U := (card_le_card sub).trans rp.le
  have pos : 0 < X.card :=
    (best_pos δ (z++p).length).trans_le (best_le δ le_rfl)
  have lo : best δ W ≤ X.card := best_le δ (by simp only [List.length_append]; omega)
  have hi : X.card ≤ best δ V := by
    unfold X
    rw [out_append]
    exact (go_le ..).trans rz.le
  have bill : 2*Fintype.card Q*(Fintype.card Q-1) ≤ 2*(Fintype.card Q)^2 := by
    rw [pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  apply combine_cost (best_anti δ (show U ≤ T by omega)) size lo hi
  refine nested sc sub (p:=p) (z:=z++p) (by unfold R; omega) pos (go_sub ..) ?_
  constructor
  · intro w _
    rw [go_append]
    exact go_sub ..
  · intro w hw
    unfold R
    rw [← out_append]
    have h : best δ T ≤ (out δ (p++(w++p))).card :=
      best_le δ (by simp only [List.length_append]; omega)
    omega
  intro w hw
  unfold X
  rw [← out_append]
  have h : best δ W ≤ (out δ ((z++p)++((w++p)++(z++p)))).card :=
    best_le δ (by simp only [List.length_append]; omega)
  unfold X at lo
  omega

#print axioms profile

end Cerny173.Scale
