/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import CubeClock177
public import RankFloor177

/-!
# A simultaneous bound for all optimizers on one finite scale band
-/

@[expose] public section

noncomputable section

namespace Cerny177.Short

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny173.Scale Cerny176.Traces
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w : List A} {c x b E : ℝ} {a i j k d h m n r K L U V W T B : ℕ}

variable [Nonempty Q]

/-- The tested coefficient may be any positive number up to n²/(16K).
The same input data bound all minimizers of all these prices. -/
theorem finite_band (sc : TransitiveAction δ) (slow : Slow δ a r)
    (nq : n = Fintype.card Q) (pa : 0 < a) (ak : 2*a ≤ K) (kn : K ≤ n)
    (needed : (11*j+1)*4^(11*j+1) ≤ h) (hn : h ≤ n)
    (thin : 600*a*(best δ (n^3/h)-best δ (n^3/K)) ≤ n)
    (pc : 0 < c) (cost : c ≤ (n:ℝ)^2 / ((16*K : ℕ) : ℝ)) (pw : Priced δ c w) :
    j*w.length ≤ n^3 ∧ n ≤ 2*a*(#(out δ w)-r) := by
  have kp : 0 < K := by omega
  have pn : 0 < n := by omega
  have clock : 2*a*(n^3/K) ≤ n^3 :=
    (Nat.mul_le_mul_right _ ak).trans (Nat.mul_div_le _ _)
  obtain ⟨cp,cheap⟩ := low_cost kp kn cost
  obtain ⟨U,aU,base,pay,jump⟩ :=
    choose_short (δ := δ) nq (Nat.succ_pos _) needed hn
  have small : 600*a*(best δ U - best δ (n^3/K)) ≤ n :=
    (Nat.mul_le_mul_left _ (by have := best_anti δ aU; omega :
      best δ U - best δ (n^3/K) ≤ best δ (n^3/h) - best δ (n^3/K))).trans thin
  have band := thin_band slow nq pn pa clock small
  have bill := short_cost sc nq band base pc cheap pw
  refine ⟨tiny_time cp (by omega : 11*j ≤ 11*j+1) pay jump bill,?_⟩
  have preliminary := initial_price pw pc.le
  rw [←nq] at preliminary
  have wb : w.length ≤ n^3/K := by
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [preliminary,cheap,(Nat.cast_nonneg w.length : (0:ℝ) ≤ _)]
  exact early_rank slow nq pn ((Nat.mul_le_mul_left _ wb).trans clock)

#print axioms finite_band

end Cerny177.Short
