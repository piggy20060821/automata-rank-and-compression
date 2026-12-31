/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PeakMenu178
public import PeakGap178

/-!
# A genuine extension increases the discounted mass of a marked point
-/

@[expose] public section

noncomputable section

namespace Cerny178.Peak

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ}

def score (δ : A → Q → Q) (f : Q → ℝ) (r : ℝ) (u : List A) (i : Q) :=
  r^u.length * act δ u f i

theorem score_cap (δ : A → Q → Q) (nn : 0 ≤ f) (hr : 0 < r) (hu : r < 1)
    (u : List A) (i : Q) : score δ f r u i ≤ mass f := by
  apply le_trans (mul_le_of_le_one_left (act_nonneg δ u nn i) (pow_le_one₀ hr.le hu.le))
  rw [← mass_act δ u f]
  exact single_le_sum (s := univ) (f := act δ u f) (fun z _ ↦ act_nonneg δ u nn z)
    (mem_univ i)

theorem score_step (nn : 0 ≤ f) (hr : 0 < r) (hu : r < 1)
    (le : u.length ≤ L) (t : List A) (h : run δ u z = i) :
    r^L * score δ f r t z ≤ score δ f r (t++u) i := by
  subst i
  unfold score
  rw [List.length_append, pow_add, act_cat, mul_left_comm, ← mul_assoc]
  have e : act δ t f z ≤ act δ u (act δ t f) (run δ u z) := by
    rw [act_apply δ u]
    have a := single_le_sum (s := univ)
      (f := fun j ↦ if run δ u j = run δ u z then act δ t f j else 0)
      (fun j _ ↦ by split; exact act_nonneg δ t nn j; exact le_rfl) (mem_univ z)
    rw [ite_eq_left rfl] at a
    exact a
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hu.le le)
    (pow_nonneg hr.le _)) e (act_nonneg δ t nn z) (by positivity)

theorem score_join (nn : 0 ≤ f) (hr : 0 < r) (hu : r < 1)
    (hi : i ∈ B) (le : w.length ≤ L) (u : List A) :
    r^L * (score δ f r u i + r^u.length * shared δ B i (act δ u f) w) ≤
      score δ f r (u++w) (run δ w i) := by
  unfold score
  rw [← mul_add,List.length_append,act_cat,pow_add,← mul_assoc,mul_comm (r^L)]
  have non : 0 ≤ shared δ B i (act δ u f) w := sum_nonneg fun j _ ↦ by
    split
    · exact act_nonneg δ u nn j
    exact le_rfl
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hu.le le)
    (pow_nonneg hr.le _)) (shared_add (act_nonneg δ u nn) hi δ w)
      (add_nonneg (act_nonneg δ u nn i) non) (by positivity)

/-- A common large atom need not be chosen in advance. Any atom of discounted
mass at least β can be routed to a strictly larger one. -/
theorem increase (sc : TransitiveAction δ) (nn : 0 ≤ f)
    (c : Gap δ b t v y) (len : t.length ≤ 2*Fintype.card Q)
    (s : Silent δ v y f x (rate H n) e) (size : Fintype.card Q = n)
    (pos : 0 < n) (pk : 1 ≤ K) (budget : 4*K*(K+1) ≤ H) (ph : 4 ≤ H)
    (pb : 0 < β) (tiny : 512*H*n*e^2 < β^2)
    (hi : i ∈ changed δ b t v y) (menu : Joins δ K ((K+1)*n) (changed δ b t v y) i)
    (u : List A) (z : Q) (hit : β ≤ score δ f (rate H n) u z) :
    ∃ a : List A, ∃ j, score δ f (rate H n) u z + β/(8*K) ≤ score δ f (rate H n) a j := by
  obtain ⟨r,lr,p⟩ := sc.short z i
  have hl : r.length ≤ (K+1)*n := by
    apply le_trans _ (Nat.le_mul_of_pos_left n (Nat.succ_pos K))
    omega
  obtain ⟨hr,hu⟩ := good_discount pos (by omega : 1 ≤ H)
  have a := score_step (r := rate H n) nn hr hu hl u p
  have q := gap_pressure c len s size pos ph pb tiny nn hi (u++r)
  obtain ⟨w,lw,j⟩ := menu.share hi (act_nonneg δ (u++r) nn)
  have pc : 0 < rate H n := hr
  have b' := mul_le_mul_of_nonneg_left j (pow_nonneg pc.le (u++r).length)
  rw [mul_left_comm] at b'
  have price := score_join (δ := δ) (r := rate H n) nn hr hu hi lw (u++r)
  refine ⟨_,_,growth pk pb (discount pk pos budget) hit a ?_ price⟩
  exact q.trans (add_le_add le_rfl b')

/-- This abstract endpoint contradiction requires no preselected optimizing word. -/
theorem no_growth (δ : A → Q → Q) (nn : 0 ≤ f) (hr : 0 < r) (hu : r < 1)
    (pb : 0 < β) (b0 : 0 < x) (mf : β * Fintype.card Q ≤ mass f) (i : Q)
    (rise : ∀ (u : List A) (z : Q), β ≤ score δ f r u z →
      ∃ a : List A, ∃ j, score δ f r u z + x ≤ score δ f r a j) : False := by
  have attain (m : ℕ) : ∃ u : List A, ∃ z, β + m*x ≤ score δ f r u z := by
    induction m with
    | zero =>
      have large : ∃ z, β ≤ f z := by
        by_contra! all
        have q : mass f < ∑ _x : Q, β :=
          sum_lt_sum_of_nonempty ⟨i,mem_univ _⟩ (fun z _ ↦ all z)
        rw [sum_const,nsmul_eq_mul,card_univ] at q
        linarith
      obtain ⟨z,hz⟩ := large
      exact ⟨[],z,by simpa [score] using hz⟩
    | succ m ih =>
      obtain ⟨u,z,q⟩ := ih
      obtain ⟨a,j,h⟩ := rise u z (le_trans (le_add_of_nonneg_right (by positivity)) q)
      exact ⟨a,j,by rw [Nat.cast_succ]; linarith⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (mass f / x)
  obtain ⟨u,z,q⟩ := attain m
  have k := q.trans (score_cap δ nn hr hu u z)
  exact (div_lt_iff₀ b0 |>.mp hm).not_ge (by linarith)

#print axioms increase
#print axioms no_growth

end Cerny178.Peak
