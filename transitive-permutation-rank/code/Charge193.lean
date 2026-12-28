/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Prices193
public import Total193

/-!
# The finite-scale bill for all repeated choices at a single fibre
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
theorem bill (ps : 0 < s) (pd : 0 < d) (pk : 0 < k) (ks : k ≤ s)
    (lg : 64*s^14*d^4 ≤ n) :
    let G := s^3*d
    let T := n*k/G+1
    let B := n*T*(d*k)
    let C := n*(128*k^2*(k+1)*G)*(d*(4*(k+1)*G))
    s^3*(B+(4*G+1)*(C+n)) ≤ 10247*n^2*k^2 := by
  let G := s^3*d
  let T := n*k/G+1
  let B := n*T*(d*k)
  let C := n*(128*k^2*(k+1)*G)*(d*(4*(k+1)*G))
  obtain ⟨pg,_,_,upper,tight,_⟩ := parameters ps pd pk ks lg
  have h : G*B ≤ 2*n^2*k^2*d := by
    calc
      _ = n*(d*k)*(T*G) := by unfold B; ring
      _ ≤ n*(d*k)*(2*n*k) := Nat.mul_le_mul_left _ upper
      _ = _ := by ring
  have sum := Nat.add_le_add h (echo pg pk pd tight)
  apply Nat.le_of_mul_le_mul_right _ pd
  calc
    _ = G*B + G*((4*G+1)*(C+n)) := by
      change s^3*(B+(4*G+1)*(C+n))*d = _
      rw [← Nat.mul_add, Nat.mul_right_comm]
    _ ≤ 2*n^2*k^2*d+10245*n^2*k^2*d := sum
    _ = _ := by ring

#print axioms bill

end Activity

end Cerny193
