/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PriceFamily179

/-!
# Curvature with quadratic prices and a linear sampling budget
-/

@[expose] public section

noncomputable section

namespace Cerny180

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet Cerny179.Priced
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}

namespace Deep

def mult (β t : ℝ) : ℝ := 1 + β*t

def price2 (β t : ℝ) : ℝ := t * mult β t

theorem one_mult (bl : 0 ≤ β) (tl : 0 ≤ t) : 1 ≤ mult β t :=
  le_add_of_nonneg_right (mul_nonneg bl tl)

theorem price2_pos (bl : 0 ≤ β) (tp : 0 < t) : 0 < price2 β t :=
  mul_pos tp (zero_lt_one.trans_le (one_mult bl tp.le))

theorem price2_mono (bl : 0 ≤ β) (tl : 0 ≤ t) (ts : t ≤ s) :
    price2 β t ≤ price2 β s := by
  unfold price2 mult
  gcongr
  exact tl.trans ts

theorem first_order (tp : 0 < τ) (close : |x| ≤ τ/2) (al : 0 ≤ α) (au : α ≤ 1)
    (small : α * |b-a| ≤ τ) :
    α*(b-a)^2 ≤ 4*τ*(rem τ x a + rem τ x b) := by
  let h := α*(b-a)/(2*τ)
  have hτ : 2*τ*h = α*(b-a) := mul_div_cancel₀ _ (by positivity)
  have lim : |h| ≤ 1/2 := by
    unfold h
    rw [abs_div,abs_mul,abs_of_nonneg al,abs_of_pos (by positivity : 0 < 2*τ)]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [small]
  obtain ⟨hl,hu⟩ := abs_le.mp lim
  obtain ⟨xl,xu⟩ := abs_le.mp close
  have l : -(1/2) ≤ clipSlope τ x :=
    le_max_of_le_right (le_min (by norm_num) ((le_div_iff₀ tp).mpr (by linarith)))
  have r : clipSlope τ x ≤ 1/2 :=
    max_le (by norm_num) ((min_le_right ..).trans ((div_le_iff₀ tp).mpr (by linarith)))
  have u := support (b:=clipSlope τ x-h) tp (by linarith) (by linarith) a
  have v := support (b:=clipSlope τ x+h) tp (by linarith) (by linarith) b
  have h1 : h*(b-a)-τ*h^2 ≤ rem τ x a + rem τ x b := by
    unfold rem
    unfold huber at u v ⊢
    linarith only [u,v]
  have h2 : 4*τ*(h*(b-a)-τ*h^2) = 2*α*(b-a)^2-(α*(b-a))^2 := by
    rw [show (α*(b-a))^2 = (2*τ*h)^2 from (congrArg (·^2) hτ).symm]
    linear_combination 2*(b-a)*hτ
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*τ by positivity),h2,
    mul_nonneg (mul_nonneg al (sub_nonneg.mpr au)) (sq_nonneg (b-a))]

theorem bend_centre (tp : 0 < τ) (close : |x| ≤ τ/2) (al : 0 ≤ α) (au : α ≤ 1)
    (bl : 1 ≤ B) (small : α * |b-a| ≤ τ*B) :
    α^2 * ((b-a)^2/B) ≤ 4*τ*(rem τ x a + rem τ x b) := by
  have bp : 0 < B := zero_lt_one.trans_le bl
  have α2 : α^2 ≤ α := by nlinarith
  have lim : α^2/B ≤ 1 := (div_le_one bp).mpr ((α2.trans au).trans bl)
  have fits : α^2/B * |b-a| ≤ τ := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ bp).mpr ((mul_le_mul_of_nonneg_right α2 (abs_nonneg _)).trans small)
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  exact first_order tp close (by positivity) lim fits

variable {I : Type*} {R : Finset I} {q zeta price : I → ℝ}

/-- The tangent estimate only needs a bound after rescaling all the
deviations by one common scalar. The normalizing costs vary with i. -/
theorem bend_control (tp : 0 < τ) (close : |x| ≤ τ/2)
    (nn : 0 ≤ n) (ep : 0 < ε)
    (bl : 0 ≤ β) (pc : ∀ i ∈ R, 0 < price i) (small : ε^2 ≤ τ^2 * β)
    (pq : ∀ i ∈ R, 0 ≤ q i) (sum : ∑ i ∈ R, q i ≤ 1)
    (law : ∀ i ∈ R, (zeta i - a)^2 / price2 β (price i) ≤
       2*n*∑ j ∈ R, q j*((zeta j-a)^2/mult β (price j)))
    (hit : ∃ i ∈ R, ε^2 * price2 β (price i) ≤ (zeta i - a)^2) :
    ε^2 ≤ 8*n*τ*(rem τ x a + ∑ j ∈ R, q j*rem τ x (zeta j)) := by
  obtain ⟨i,ri,hi⟩ := hit
  obtain ⟨m,rm,top⟩ := R.exists_max_image (fun j ↦ (zeta j-a)^2 / price2 β (price j)) ⟨i,ri⟩
  let M := (zeta m-a)^2 / price2 β (price m)
  have em : ε^2 ≤ M := 
    ((le_div_iff₀ (price2_pos bl (pc i ri))).mpr hi).trans (top i ri)
  have mp : 0 < M := (sq_pos_of_pos ep).trans_le em
  let h := Real.sqrt (ε^2 / M)
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have heq : h^2 = ε^2 / M := Real.sq_sqrt (by positivity)
  have h1 : h ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [heq,one_pow]
    exact (div_le_one mp).mpr em
  have eq : h^2*M = ε^2 := heq ▸ div_mul_cancel₀ _ mp.ne'
  have fits (j) (rj : j ∈ R) : h * |zeta j-a| ≤ τ * mult β (price j) := by
    have pos := pc j rj
    have blim := one_mult bl pos.le
    have mpj : 0 < mult β (price j) := zero_lt_one.trans_le blim
    apply le_of_sq_le_sq _ (mul_pos tp mpj).le
    rw [mul_pow,sq_abs,mul_pow]
    have ub : (zeta j-a)^2 ≤ M*price2 β (price j) :=
      (div_le_iff₀ (price2_pos bl pos)).mp (top j rj)
    calc
      _ ≤ h^2*(M*price2 β (price j)) := mul_le_mul_of_nonneg_left ub (sq_nonneg h)
      _ = ε^2 * price2 β (price j) := by rw [← mul_assoc,eq]
      _ ≤ τ^2*β * price2 β (price j) :=
        mul_le_mul_of_nonneg_right small (price2_pos bl pos).le
      _ = τ^2*(β*price j * mult β (price j)) := by unfold price2; ring
      _ ≤ _ := by
        rw [sq (mult β (price j))]
        have b : β*price j ≤ mult β (price j) := le_add_of_nonneg_left zero_le_one
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b mpj.le) (sq_nonneg τ)
  have H := sum_le_sum fun j rj ↦ mul_le_mul_of_nonneg_left
    (bend_centre tp close h0 h1 (one_mult bl (pc j rj).le) (fits j rj)) (pq j rj)
  simp only [mul_left_comm (q _) (h^2),mul_left_comm (q _) (4*τ),
    ← mul_sum] at H
  simp only [mul_add (q _) (rem τ x a),sum_add_distrib,← sum_mul] at H
  have hs := mul_le_of_le_one_left (rem_pos tp x a) sum
  have Hlaw : M ≤ _ := law m rm
  linarith only [mul_le_mul_of_nonneg_left Hlaw (sq_nonneg h),eq,
    mul_le_mul_of_nonneg_left H (show 0 ≤ 2*n by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ 8*n*τ by positivity)]

#print axioms bend_control

end Deep

end Cerny180
