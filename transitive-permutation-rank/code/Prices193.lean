/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Selector193

/-!
# Integer prices for an initial family and repeated tests of its excess
-/

@[expose] public section

noncomputable section

namespace Cerny193

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Activity

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t s g d r H M N G B J₀ T₀ : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two Cerny149 Cerny150
variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype Q] [DecidableEq Q] in
theorem parameters (ps : 0 < s) (pd : 0 < d) (pk : 0 < k) (ks : k ≤ s)
    (lg : 64*s^14*d^4 ≤ n) :
    let G := s^3*d
    let T := n*k/G+1
    0 < G ∧ 64*k^2*G ≤ n ∧ n*k ≤ T*G ∧ T*G ≤ 2*n*k ∧ k^2*G^4 ≤ n ∧ s ≤ n := by
  let G := s^3*d
  have pg : 0 < G := by unfold G; positivity
  have huge : 64*s^2*G^4 ≤ n := by
    rw [show 64*s^2*G^4 = 64*s^14*d^4 by unfold G; ring]
    exact lg
  have sn : s ≤ n := by
    calc
      _ ≤ s^2 := Nat.le_self_pow (by decide) _
      _ ≤ 64*s^2 := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ 64*s^2*G^4 := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ _ := huge
  have fee : 64*k^2*G^4 ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ks 2))).trans huge
  have room : 64*k^2*G ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans fee
  have short : G ≤ n*k := (Nat.le_mul_of_pos_left G
    (by positivity : 0 < 64*k^2)).trans (room.trans (Nat.le_mul_of_pos_right n pk))

  have low : n*k ≤ (n*k/G+1)*G := by
    rw [mul_comm _ G]
    exact (Nat.lt_mul_div_succ _ pg).le
  have high : (n*k/G+1)*G ≤ 2*n*k := by
    rw [Nat.succ_mul,Nat.mul_assoc,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) short
  have tight : k^2*G^4 ≤ n := by
    rw [Nat.mul_assoc] at fee
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans fee
  exact ⟨pg,room,low,high,tight,sn⟩

omit [Fintype Q] [DecidableEq Q] in
theorem echo (pg : 0 < G) (pk : 0 < k) (pd : 0 < d)
    (tight : k^2*G^4 ≤ n) :
    let C := n*(128*k^2*(k+1)*G)*(d*(4*(k+1)*G))
    G*((4*G+1)*(C+n)) ≤ 10245*n^2*k^2*d := by
  let C := n*(128*k^2*(k+1)*G)*(d*(4*(k+1)*G))
  have a : C ≤ 2048*n*k^4*G^2*d := by
    calc
      _ = 512*n*k^2*G^2*d*(k+1)^2 := by unfold C; ring
      _ ≤ 512*n*k^2*G^2*d*(2*k)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring

  have b : n ≤ n*k^4*G^2*d := by
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have c : C+n ≤ 2049*n*k^4*G^2*d := by
    rw [show 2049*n*k^4*G^2*d = 2048*n*k^4*G^2*d+n*k^4*G^2*d by ring]
    exact Nat.add_le_add a b
  calc
    _ ≤ G*(5*G*(2049*n*k^4*G^2*d)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (by omega) c)
    _ = 10245*n*k^2*d*(k^2*G^4) := by ring
    _ ≤ 10245*n*k^2*d*n := Nat.mul_le_mul_left _ tight
    _ = _ := by ring

#print axioms parameters
#print axioms echo

end Activity

end Cerny193
