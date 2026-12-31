/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkPair179

/-!
# The scalar fee recovers the large-reading tails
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

namespace Reading

variable {u v : Reading} {t α β : ℝ}

theorem small_of_near (V : u.Valid ρ ε) (rp : 0 < ρ) (tp : 0 < τ)
    (e : 16*ε ≤ ρ*τ) (tc : t ≤ ε) (lo : u.miss-t < ρ*τ/2) :
    u.pos ≤ τ ∧ u.neg ≤ τ := by
  have h := mul_le_mul_of_nonneg_left V.mass tp.le
  have f := rp.trans_le V.mass
  exact ⟨(div_le_iff₀ f).mpr (by linarith only [V.linkP,e,tc,lo,h,mul_pos rp tp]),
    (div_le_iff₀ f).mpr (by linarith only [V.linkN,e,tc,lo,h,mul_pos rp tp])⟩

theorem relative (V : u.Valid ρ ε) (rp : 0 < ρ) (tp : 0 < τ)
    (e : 16*ε ≤ ρ*τ) (tc : t ≤ ε) (big : ρ*τ/2 ≤ b) (top : u.miss-t ≤ b) :
    ρ * |u.signed| ≤ 2*b := by
  have fp := rp.trans_le V.mass
  have p : 0 ≤ u.pos := div_nonneg V.loP fp.le
  have m : 0 ≤ u.neg := div_nonneg V.loN fp.le
  have q : u.F*u.pos = u.plus := mul_div_cancel₀ _ fp.ne'
  have h : u.F*u.neg = u.minus := mul_div_cancel₀ _ fp.ne'
  have lo := (mul_pos rp tp).le
  have a : ρ*u.pos ≤ 2*b := by
    linarith only [q,mul_le_mul_of_nonneg_right V.mass p,e,big,top,tc,V.linkP,lo]
  have c : ρ*u.neg ≤ 2*b := by
    linarith only [h,mul_le_mul_of_nonneg_right V.mass m,e,big,top,tc,V.linkN,lo]
  rw [← abs_of_pos rp,← abs_mul,abs_le,signed]
  constructor <;> linarith only [a,c,mul_nonneg rp.le p,mul_nonneg rp.le m]

theorem big_bill (V : u.Valid ρ ε) (W : v.Valid ρ ε) (rp : 0 < ρ) (tp : 0 < τ)
    (cap : 8 ≤ r*ρ*τ) (e : 16*ε ≤ ρ*τ) (tc : t ≤ ε) (big : ρ*τ/2 ≤ b)
    (l : u.miss-t ≤ b) (h : v.miss-t ≤ b) :
    ρ*(u.signed-v.signed)^2 ≤ 8*τ*(r*b^2) := by
  have z : ρ * |u.signed-v.signed| ≤ 4*b := by
    have a := relative V rp tp e tc big l
    have c := relative W rp tp e tc big h
    linarith only [a,c,mul_le_mul_of_nonneg_left (abs_sub u.signed v.signed) rp.le]
  have k := pow_le_pow_left₀ (show 0 ≤ ρ * |u.signed-v.signed| by positivity) z 2
  rw [mul_pow,sq_abs] at k
  apply le_of_mul_le_mul_left _ rp
  linarith only [k,mul_le_mul_of_nonneg_right cap (sq_nonneg b),sq_nonneg b]

theorem combined (V : u.Valid ρ ε) (W : v.Valid ρ ε) (rp : 0 < ρ) (tp : 0 < τ)
    (rl : 0 ≤ r) (cap : 8 ≤ r*ρ*τ) (e : 16*ε ≤ ρ*τ) (tc : t ≤ ε)
    (ha : 0 ≤ α ∧ α ≤ 1) (hb : 0 ≤ β ∧ β ≤ 1) :
    ρ*(u.signed-v.signed)^2 ≤ 8*τ*(u.fee τ α β r t+v.fee τ α β r t) := by
  have p := pair_nn V rp tp ha hb
  have q := pair_nn W rp tp ha hb
  have a := mul_nonneg rl (sq_nonneg (u.miss-t))
  have b := mul_nonneg rl (sq_nonneg (v.miss-t))
  have pos : 0 ≤ 8*τ := by positivity
  unfold fee
  rcases le_or_gt (ρ*τ/2) (max (u.miss-t) (v.miss-t)) with hit|under
  · have zz := big_bill V W rp tp cap e tc hit (le_max_left ..) (le_max_right ..)
    apply zz.trans
    apply mul_le_mul_of_nonneg_left _ pos
    rcases le_total (u.miss-t) (v.miss-t) with h|h
    · rw [max_eq_right h]; linarith only [p,q,a]
    rw [max_eq_left h]; linarith only [p,q,b]
  obtain ⟨h,k⟩ := max_lt_iff.mp under
  obtain ⟨l,m⟩ := small_of_near V rp tp e tc h
  obtain ⟨i,j⟩ := small_of_near W rp tp e tc k
  exact (affine_pair tp rp V W l m i j α β).trans
    (mul_le_mul_of_nonneg_left (by linarith only [a,b]) pos)

#print axioms combined

end Reading

end Cerny179.Mark
