/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pairs151

/-!
# Recovering any attainable rank after a minimum-rank quotient word
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q I : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
    {δ : A → Q → Q} {τ : A → I → I} {π : Q → I} {x y : Q}
    {u v w : List A} {a : A} {n m k h d H L B J K D T G N U V M j s t r : ℕ}


theorem Factor.finish {w : List A} (p : Factor δ τ π) (low : Bottom τ w) (v : List A) :
    ∃ u : List A, u.length ≤ (out δ w).card * (pool π).card ∧
       (out δ (w++u)).card ≤ (out δ v).card := by
  by_cases more : (out δ v).card < (out δ w).card
  · obtain ⟨z,c,l⟩ := p.drop low more
    obtain ⟨u,t,m⟩ := p.finish (low.after z) v
    refine ⟨z++u,?_,by simpa only [List.append_assoc] using m⟩
    have h := Nat.mul_le_mul_right (pool π).card l
    rw [Nat.succ_mul] at h
    rw [List.length_append]
    omega
  exact ⟨[],Nat.zero_le _,by simpa using le_of_not_gt more⟩
termination_by (out δ w).card

theorem Factor.through (p : Factor δ τ π) (ps : 1 ≤ s)
    (small : ∀ i, 2*s*(cell π i).card ≤ Fintype.card Q)
    (paid : ∃ w, 2*s*w.length ≤ Fintype.card Q^3 ∧ Bottom τ w) (v : List A) :
    ∃ u : List A, s*u.length ≤ Fintype.card Q^3 ∧
      (out δ u).card ≤ (out δ v).card := by
  obtain ⟨w,b,h⟩ := paid
  obtain ⟨u,c,g⟩ := p.finish h v
  have cap : (pool π).card ≤ Fintype.card Q*(Fintype.card Q/(2*s)) :=
    pool_bound (fun i ↦ (Nat.le_div_iff_mul_le (by omega : 0 < 2*s)).mpr
      (by rw [Nat.mul_comm]; exact small i))
  let n := Fintype.card Q
  have r : 2*s*u.length ≤ n^3 := by
    calc
      _ ≤ 2*s*(n*(n*(n/(2*s)))) :=
        Nat.mul_le_mul_left _ (c.trans (Nat.mul_le_mul (card_le_univ _) cap))
      _ = n^2*(2*s*(n/(2*s))) := by ring
      _ ≤ n^2*n := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
      _ = _ := (pow_succ n 2).symm
  refine ⟨w++u,?_,g⟩
  rw [Nat.mul_assoc] at b r
  rw [List.length_append,Nat.mul_add]
  change 2*(s*u.length) ≤ Fintype.card Q^3 at r
  omega

theorem cubic (δ : A → Q → Q) (v : List A) :
    ∃ w : List A, w.length ≤ Fintype.card Q^3 ∧
      (out δ w).card ≤ (out δ v).card := by
  have small := small_price (δ:=δ) (S:=univ) (k:=1)
    (fun _ ↦ subset_univ _) (by simp) v
  obtain ⟨w,h,l⟩ := small
  rw [card_univ,one_mul,← sq,← pow_succ'] at h
  exact ⟨w,h,l⟩

#print axioms Factor.through

end Cerny151
