/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Sources113

/-!
# One sum pays all short paths and all exceptional prefixes
-/

@[expose] public section

noncomputable section

namespace Cerny113

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

open Cerny110 Cerny111 Cerny112

variable {g : Q → Q} {I : Q → Finset Q} {F' : Q → List A} {L W H' : ℕ}

def fund (g : Q → Q) (r k L a : ℕ) := reserve g k r a + 2*L*(a/k)

theorem fund_mono (g : Q → Q) (r k L : ℕ) (le : i ≤ j) :
    fund g r k L i ≤ fund g r k L j :=
  Nat.add_le_add (reserve_mono _ _ _ le) (Nat.mul_le_mul_left _ (Nat.div_le_div_right le))

theorem fund_many (g : Q → Q) (r L : ℕ) (pos : 0 < k) (le : i+k ≤ j) :
    fund g r k L i + 2*L ≤ fund g r k L j := by
  have b := Nat.div_le_div_right (c:=k) le
  rw [Nat.add_div_right i pos] at b
  have u := Nat.mul_le_mul_left (2*L) b
  rw [Nat.mul_succ] at u
  have c := reserve_mono g k r (show i ≤ j by omega)
  unfold fund
  omega

theorem fund_two (g : Q → Q) (r k L : ℕ) (le : i+2 ≤ j) :
    fund g r k L i + 2*ask g (r-j+k) ≤ fund g r k L j := by
  have b := Nat.mul_le_mul_left (2*L) (Nat.div_le_div_right (c:=k)
    (show i ≤ j by omega))
  have c := reserve_gain (r:=r) g k le
  unfold fund
  omega

theorem spend {w : List A} (sc : TransitiveAction δ)
    (G : ∀ i, piece g i ⊆ out δ (F' i)) (sm : ∀ i, (out δ (F' i)).card ≤ r)
    (short : ∀ i, (F' i).length ≤ L) (pos : 0 < k)
    (safe : Alone δ p (W/2+h))
    (paid : 2*w.length + fund g r k L (live δ w h).card ≤ W) :
    ∃ z : List A, z.length ≤ W/2 ∧ Hard δ (out δ z) h := by
  by_cases low : (live δ w h).card < 2
  · exact ⟨w,by omega,hard_live low⟩
  rcases choice sc p G sm (w:=w) (h:=h) (card_pos.mp (by omega)) k with
    ⟨i,d⟩|⟨u,du,m⟩
  · have a := fund_many g r L pos d
    have c := short i
    exact spend (w:=F' i++w) sc G sm short pos safe (by rw [List.length_append];omega)
  · have d := live_pair (h:=h) (w:=w) (δ:=δ) (card_pos.mp (by omega))
    have a := fund_two g r k L d
    have b : Alone δ p ((u++w).length+h) := safe.lower (by rw [List.length_append];omega)
    have c := hit_drop b m
    have cost := fund_two g r k L c
    exact spend (w:=u++w) sc G sm short pos safe (by rw [List.length_append];omega)
termination_by (live δ w h).card
decreasing_by all_goals omega

theorem cover_catch (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (p : Q)
    (G : ∀ i, piece g i ⊆ out δ (F' i)) (sm : ∀ i, (out δ (F' i)).card ≤ r)
    (short : ∀ i, (F' i).length ≤ L) (pos : 0 < k)
    (seed : (out δ w).card ≤ r) :
    Catch δ p (2*w.length + reserve g k r r + 2*L*(r/k) + (Fintype.card Q-1)) := by
  let W := 2*w.length + reserve g k r r + 2*L*(r/k)
  let h := W/2 + (Fintype.card Q-1)
  by_contra b
  have safe := no_hit b
  have a : Alone δ p (W/2+h) := safe.lower (by unfold h W;omega)
  have u := fund_mono g r k L ((card_le_card (live_sub δ w h)).trans seed)
  have paid : 2*w.length + fund g r k L (live δ w h).card ≤ W := by
    unfold fund at *
    unfold W
    omega
  obtain ⟨z,d,e⟩ := spend (w:=w) sc G sm short pos a paid
  exact bridge_catch (w:=z) sz small (p:=p) (a.lower (by omega))
    (h:=h) (by unfold h;omega) e

#print axioms cover_catch

end Cerny113

