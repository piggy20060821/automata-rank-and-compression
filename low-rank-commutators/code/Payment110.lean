/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Schedule110

/-!
# Both phases pay in physical letters, for every attainable target rank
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

variable [Fintype Q] {r L U : ℕ}

/-- A two-part budget with a cutoff k. -/
def payment (L U k r m : ℕ) :=
  (m - max r k) * L + (min m k - r) * U

theorem one_bill {m' : ℕ} (drop : m' < m) (large : r < m) :
    (if k < m then L else U) + payment L U k r m' ≤ payment L U k r m := by
  unfold payment
  split
  next hi =>
    have a : m'-max r k + 1 ≤ m-max r k := by omega
    have b := Nat.mul_le_mul_right L a
    rw [Nat.succ_mul] at b
    have c := Nat.mul_le_mul_right U (show min m' k-r ≤ min m k-r by omega)
    omega
  next lo =>
    have a : min m' k-r+1 ≤ min m k-r := by omega
    have b := Nat.mul_le_mul_right U a
    rw [Nat.succ_mul] at b
    have c := Nat.mul_le_mul_right L (show m'-max r k ≤ m-max r k by omega)
    omega

omit [Fintype Q] in
theorem two_parts
    (high : ∀ X : Finset Q, max r k < X.card →
      ∃ w : List A, w.length ≤ L ∧ (go δ X w).card < X.card)
    (low : ∀ X : Finset Q, r < X.card → X.card ≤ k →
      ∃ w : List A, w.length ≤ U ∧ (go δ X w).card < X.card) (X : Finset Q) :
    ∃ w : List A, w.length ≤ payment L U k r X.card ∧ (go δ X w).card ≤ r := by
  suffices aux : ∀ m (X : Finset Q), X.card = m →
      ∃ w : List A, w.length ≤ payment L U k r m ∧ (go δ X w).card ≤ r from aux _ X rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X size
    by_cases stop : m ≤ r
    · exact ⟨[],Nat.zero_le _,by rwa [go_nil,size]⟩
    have hop : ∃ u : List A, u.length ≤ (if k < m then L else U) ∧ (go δ X u).card < X.card := by
      split
      · exact high X (by omega)
      · exact low X (by omega) (by omega)
    obtain ⟨u,c,d⟩ := hop
    obtain ⟨v,a,b⟩ := ih _ (show (go δ X u).card < m by omega) (go δ X u) rfl
    refine ⟨u++v,?_,by rwa [go_append]⟩
    rw [List.length_append]
    exact (Nat.add_le_add c a).trans (one_bill (by omega) (by omega))

theorem possible_drop (possible : ∃ v, (out δ v).card ≤ r)
    (h : r < X.card) : ∃ v, (go δ X v).card < X.card := by
  obtain ⟨v,m⟩ := possible
  exact ⟨v,(card_le_card (go_sub δ X v)).trans_lt (m.trans_lt h)⟩

theorem Windows.pay (plan : Windows δ b i t) (sc : TransitiveAction δ)
    (possible : ∃ v, (out δ v).card ≤ r) (X : Finset Q)
    (cut : (b+i)*Fintype.card Q < (i+1)*(b*(k+1))) :
    ∃ w : List A, w.length ≤ payment t (Fintype.card Q * (Fintype.card Q-1) / 2) k r X.card ∧
      (go δ X w).card ≤ r := by
  apply two_parts
  · intro Z big
    apply plan.fast sc
    · exact cut.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left b (by omega)))
    exact possible_drop possible (by omega)
  · intro Z big _
    exact cheap (possible_drop possible big)

theorem Windows.whole (plan : Windows δ b i t) (sc : TransitiveAction δ)
    (possible : ∃ v, (out δ v).card ≤ r)
    (cut : (b+i)*Fintype.card Q < (i+1)*(b*(k+1))) :
    ∃ w : List A, w.length ≤ payment t (Fintype.card Q * (Fintype.card Q-1) / 2) k r
      (Fintype.card Q) ∧ (out δ w).card ≤ r := by
  simpa only [out,card_univ] using plan.pay sc possible univ cut

#print axioms Cerny110.Windows.whole
#print axioms Cerny110.Chain.from_any
#print axioms Cerny110.Chain.short_select

end Cerny110
