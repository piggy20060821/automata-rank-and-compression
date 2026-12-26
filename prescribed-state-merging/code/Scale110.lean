/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Payment110
public import Mathlib.Tactic.Ring

/-!
# A finite recursion using only integer horizons and integer loss tests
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

variable {M n a₀ C₀ d L : ℕ}

def width (a b : ℕ) := 8 * a * (b+1)

def inward (g : ℕ → ℕ) (a b : ℕ) :=
  4*a*width a b + 2*g (width a b)

def threshold (g : ℕ → ℕ) (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, a => max (inward g a b) (threshold g b i (inward g a b))

theorem width_pos (pa : 0 < a₀) (b : ℕ) : 0 < width a₀ b :=
  Nat.mul_pos (Nat.mul_pos (by decide) pa) (Nat.succ_pos _)

theorem width_le (g : ℕ → ℕ) (pa : 0 < a₀) (b : ℕ) :
    width a₀ b ≤ inward g a₀ b := by
  unfold inward
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right ..)

theorem inward_pos (g : ℕ → ℕ) (pa : 0 < a₀) (b : ℕ) :
    0 < inward g a₀ b := (width_pos pa b).trans_le (width_le g pa b)

theorem inward_room (g : ℕ → ℕ) (enough : inward g a₀ b ≤ n)
    (price : inward g a₀ b * h ≤ n*n) :
    g (width a₀ b) * (h + (n-1)) ≤ n*n ∧
      2*a₀ * width a₀ b * (h + (n-1)) ≤ n*n := by
  let r := inward g a₀ b
  have sum : r * (h+(n-1)) ≤ 2*(n*n) := by
    have small := Nat.mul_le_mul enough (show n-1 ≤ n by omega)
    rw [Nat.mul_add]
    dsimp [r]
    omega
  have l : 2*g (width a₀ b) ≤ r := by unfold r inward; omega
  have m : 2*(2*a₀*width a₀ b) ≤ r := by
    unfold r inward
    rw [← Nat.mul_assoc,← Nat.mul_assoc,show (2:ℕ)*2=4 by decide]
    omega
  have f (z : ℕ) (c : 2*z ≤ r) : z * (h+(n-1)) ≤ n*n := by
    have u := (Nat.mul_le_mul_right _ c).trans sum
    rw [Nat.mul_assoc] at u
    omega
  exact ⟨f _ l,f _ m⟩

theorem arithmetic (g : ℕ → ℕ) (pa : 0 < a₀) (enough : inward g a₀ b ≤ n)
    (price : inward g a₀ b * h ≤ n*n) :
    let M := width a₀ b
    let e := n / M
    ∃ s, h ≤ s+1 ∧ n < M * (e+1) ∧
      n * (b * (e+e+1)) ≤ n + 2*(s+1) ∧
      a₀ * (s+1 + M * (h+(n-1))) ≤ n*n := by
  let M := width a₀ b
  let e := n/M
  have mp : 0<M := width_pos pa b
  have mn : M ≤ n := (width_le g pa b).trans enough
  have np : 0 < n := mp.trans_le mn
  have ep : 0 < e := Nat.div_pos mn mp
  let S := n * ((b+1) * (e+e+1))
  have sp : 0 < S := Nat.mul_pos np (Nat.mul_pos (by omega) (by omega))
  have c : n < M * (e+1) := Nat.lt_mul_div_succ _ mp
  have low : h ≤ S := by
    apply Nat.le_of_mul_le_mul_left _ mp
    calc
      M*h ≤ n*n := (Nat.mul_le_mul_right _ (width_le g pa b)).trans price
      _ ≤ n*(M*(e+1)) := Nat.mul_le_mul_left n c.le
      _ = M*(n*(e+1)) := by ring
      _ ≤ M*S := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        exact le_trans (by omega : e+1 ≤ e+e+1) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have upper : 2*a₀*S ≤ n*n := by
    calc
      2*a₀*S = n*(2*a₀*(b+1)*(e+e+1)) := by unfold S; ring
      _ ≤ n*(2*a₀*(b+1)*(4*e)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = n*(M*e) := by unfold M width; ring
      _ ≤ n*n := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  refine ⟨S-1,?_⟩
  rw [Nat.sub_add_cancel sp]
  have u := (inward_room g enough price).2
  change 2*a₀*M*(h+(n-1)) ≤ n*n at u
  have l : n * (b * (e+e+1)) ≤ S :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  refine ⟨low,c,l.trans (by omega),?_⟩
  change a₀*(S+M*(h+(n-1))) ≤ _
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at upper
  rw [Nat.mul_assoc, Nat.mul_assoc] at u
  omega

end Cerny110
