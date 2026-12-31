/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkPerspective179

/-!
# The two reads of a marker against arbitrary supporting lines
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

/-- Two signed error probes and the accompanying scalar failure probability. -/
structure Reading where
  F : ℝ
  plus : ℝ
  minus : ℝ
  miss : ℝ

namespace Reading

variable {u v : Reading} {F G C D t α β : ℝ}

def pos (u : Reading) := u.plus / u.F
def neg (u : Reading) := u.minus / u.F
def signed (u : Reading) := u.pos - u.neg
def pair (u : Reading) (τ α β : ℝ) :=
  gap τ α u.F u.plus + gap τ β u.F u.minus
def fee (u : Reading) (τ α β r t : ℝ) := u.pair τ α β + r*(u.miss-t)^2

structure Valid (u : Reading) (ρ ε : ℝ) : Prop where
  mass : ρ ≤ u.F
  loP : 0 ≤ u.plus
  loN : 0 ≤ u.minus
  hiP : u.plus ≤ 2
  hiN : u.minus ≤ 2
  linkP : u.plus ≤ u.miss + 2*ε
  linkN : u.minus ≤ u.miss + 2*ε

theorem pair_nn (V : u.Valid ρ ε) (rp : 0 < ρ) (tp : 0 < τ)
    (ha : 0 ≤ α ∧ α ≤ 1) (hb : 0 ≤ β ∧ β ≤ 1) : 0 ≤ u.pair τ α β := by
  have fp := rp.trans_le V.mass
  exact add_nonneg (gap_nn tp fp.le (fun h ↦ (fp.ne' h).elim) ha.1 ha.2)
    (gap_nn tp fp.le (fun h ↦ (fp.ne' h).elim) hb.1 hb.2)

theorem signed_bound (V : u.Valid ρ ε) (rp : 0 < ρ) :
    |u.signed| ≤ 2/ρ := by
  have fp := rp.trans_le V.mass
  have p : 0 ≤ u.pos := div_nonneg V.loP fp.le
  have m : 0 ≤ u.neg := div_nonneg V.loN fp.le
  have a : u.pos ≤ 2/ρ := div_le_div₀ (by norm_num) V.hiP rp V.mass
  have b : u.neg ≤ 2/ρ := div_le_div₀ (by norm_num) V.hiN rp V.mass
  rw [signed,abs_le]
  constructor <;> linarith only [p,m,a,b]

theorem small_pair (tp : 0 < τ) (rp : 0 < ρ) (lf : ρ ≤ F) (lg : ρ ≤ G)
    (lc : 0 ≤ C) (ld : 0 ≤ D) (sm : C/F ≤ τ) (sn : D/G ≤ τ) (α : ℝ) :
    ρ*(C/F-D/G)^2 ≤ 4*τ*(gap τ α F C + gap τ α G D) := by
  have h := small_gap tp (rp.trans_le lf) lc sm α
  have i := small_gap tp (rp.trans_le lg) ld sn α
  linarith only [mul_le_mul_of_nonneg_right lf (sq_nonneg (C/F-τ*α)),
    mul_le_mul_of_nonneg_right lg (sq_nonneg (D/G-τ*α)),
    mul_nonneg rp.le (sq_nonneg (C/F+D/G-2*τ*α)),h,i]

theorem affine_pair (tp : 0 < τ) (rp : 0 < ρ) (V : u.Valid ρ ε) (W : v.Valid ρ ε)
    (a : u.pos ≤ τ) (b : u.neg ≤ τ) (c : v.pos ≤ τ) (d : v.neg ≤ τ) (α β : ℝ) :
    ρ*(u.signed-v.signed)^2 ≤ 8*τ*(u.pair τ α β + v.pair τ α β) := by
  have p := small_pair tp rp V.mass W.mass V.loP W.loP a c α
  have m := small_pair tp rp V.mass W.mass V.loN W.loN b d β
  change ρ*(u.pos-v.pos)^2 ≤ _ at p
  change ρ*(u.neg-v.neg)^2 ≤ _ at m
  unfold signed pair
  linarith only [p,m,mul_nonneg rp.le (sq_nonneg (u.pos-v.pos+(u.neg-v.neg)))]

#print axioms affine_pair

end Reading

end Cerny179.Mark
