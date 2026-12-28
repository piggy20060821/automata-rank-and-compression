/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import IntegerTransition
public import Mathlib.Data.ZMod.Basic

/-!
# A binary family acting regularly on the seed in each starting position
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

/-- Each letter acts bijectively and each row of the seed table has exactly
one entry of each kind. Nothing more about the positions will be needed. -/
structure Selector (V : Type*) (d : ℕ) where
  move : Bool → V → V
  perm : ∀ b, Function.Bijective (move b)
  seed : V → List Bool
  size : ∀ u, (seed u).length = d
  row : ∀ x, Function.Bijective (fun u ↦ run move (seed u) x)

variable {M d : ℕ}

def digit (b : Bool) (x : ZMod M) : ZMod M := 2*x + if b then 1 else 0

theorem digit_perm (cop : Nat.Coprime 2 M) (b : Bool) :
    Function.Bijective (digit (M:=M) b) := by
  have u : IsUnit (2 : ZMod M) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      (ZMod.unitOfCoprime 2 cop).isUnit
  have inj : Function.Injective (digit (M:=M) b) := by
    intro x y e
    unfold digit at e
    exact u.mul_right_inj.mp (add_right_cancel e)
  have : NeZero M := ⟨by rintro rfl; norm_num at cop⟩
  exact ⟨inj,Finite.injective_iff_surjective.mp inj⟩

theorem write_digit (M d z : ℕ) (small : z < 2^d) :
    ∃ w : List Bool, w.length = d ∧
      ∀ x : ZMod M, run digit w x = 2^d*x+z := by
  induction d generalizing z with
  | zero =>
    simp only [pow_zero] at small
    obtain rfl : z = 0 := by omega
    exact ⟨[],rfl,by simp⟩
  | succ d ih =>
    rw [pow_succ] at small
    obtain ⟨w,len,ev⟩ := ih (z/2) (by omega)
    refine ⟨w ++ [decide (z%2 = 1)],by simp [len],?_⟩
    intro x
    rw [run_cat,Function.comp_apply,ev,run_cons,run_nil,digit,pow_succ]
    have r : z = 2*(z/2)+z%2 := by omega
    have val : (z:ZMod M) = 2*((z/2:ℕ):ZMod M)+((z%2:ℕ):ZMod M) := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        congrArg (fun v : ℕ ↦ (v : ZMod M)) r
    rw [val]
    rcases show z%2 = 0 ∨ z%2 = 1 by omega with e|e <;> simp [e] <;> ring

def modular [NeZero M] (cop : Nat.Coprime 2 M) (enough : M ≤ 2^d) :
    Selector (ZMod M) d := by
  have can (u : ZMod M) := write_digit M d u.val (u.val_lt.trans_le enough)
  choose w len ev using can
  refine ⟨digit,digit_perm cop,w,len,?_⟩
  intro x
  simp only [ev,ZMod.natCast_zmod_val]
  exact ⟨fun _ _ h ↦ add_left_cancel h,fun y ↦ ⟨y-2^d*x,by ring⟩⟩

#print axioms modular

end Binary
end Cerny195
