/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Offers113

/-!
# Eliminating every pair below a fixed distance in a real image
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

def price (n m : ℕ) := m * (n-1-m)

theorem price_step (cap : 2*(m+1) ≤ n) :
    price n (m+1) = price n m + (n-2*(m+1)) := by
  have e : n-1-m = (n-1-(m+1))+1 := by omega
  unfold price
  rw [e,Nat.succ_mul,Nat.mul_succ m (n - 1 - (m+1))]
  omega

theorem hard_live (sm : (live δ w h).card < 2) : Hard δ (out δ w) h := by
  intro x mx y my pay
  by_contra ne
  exact (Nat.not_lt_of_le (live_pair (w:=w) (h:=h)
    ⟨x,mem_live.mpr ⟨mx,y,my,pay,ne⟩⟩)) sm

/-- No synchronizing assumption is needed to reach an image with
no remaining distinct pair of the given price. -/
theorem eliminate (sc : TransitiveAction δ) (sz : Fintype.card Q = n)
    (cap : 2*m ≤ n) (low : (live δ w h).card < 2*(m+1))
    (safe : Alone δ p (w.length + price n m + h)) :
    ∃ u : List A, u.length ≤ price n m ∧ Hard δ (out δ (u++w)) h := by
  induction m generalizing w with
  | zero => exact ⟨[],Nat.zero_le _,by simpa using hard_live low⟩
  | succ m ih =>
    rw [price_step cap] at safe ⊢
    by_cases extra : (live δ w h).card < 2*(m+1)
    · obtain ⟨u,d,e⟩ := ih (w:=w) (by omega) extra (safe.lower (by omega))
      exact ⟨u,by omega,e⟩
    obtain ⟨u,d,e⟩ := many_retire sc (w:=w) (h:=h)
      (card_pos.mp (by omega)) (p:=p) (safe.lower (by omega))
    obtain ⟨z,b,f⟩ := ih (w:=u++w) (by omega) (by omega)
      (safe.lower (by rw [List.length_append];omega))
    exact ⟨z++u,by rw [List.length_append];omega,by rwa [List.append_assoc]⟩

theorem bridge_catch (sz : 2 ≤ Fintype.card Q) (small : (out δ v).card ≤ 1)
    (safe : Alone δ p h) (d : w.length + (Fintype.card Q-1) ≤ h) :
    ¬ Hard δ (out δ w) h := by
  intro hard
  by_cases low : (out δ w).card ≤ 1
  · obtain ⟨y,no,a,b,c⟩ := basic_catch sz p low
    exact no (safe a (by omega) (mem_singleton_self _) c).symm
  obtain ⟨x,mx,y,my,pay,no⟩ := any_pair (w:=w) small (by omega)
  exact no (hard mx my (pay.extend d))

theorem active_bound (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (p : Q) (eq : Fintype.card Q = n)
    (cap : 2*m ≤ n) (low : (live δ w h).card < 2*(m+1))
    (room : w.length + price n m + (n-1) ≤ h) :
    Catch δ p (w.length + price n m + h) := by
  by_contra b
  have safe := no_hit b
  obtain ⟨u,d,e⟩ := eliminate sc eq cap low safe
  exact bridge_catch (w:=u++w) sz small (p:=p) (safe.lower (by omega))
    (by rw [List.length_append];omega) e

theorem rank_bound (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (p : Q) (eq : Fintype.card Q = n)
    (w : List A) (mdef : m = ((out δ w).card - 1)/2) :
    Catch δ p (2*(w.length + price n m) + (n-1)) := by
  by_contra b
  have safe := no_hit b
  let h := w.length + price n m + (n-1)
  have l := card_le_card (live_small (w:=w) (p:=p) (h:=h)
    (safe.lower (by unfold h;omega)))
  have c := free_count δ p w
  have u := card_le_univ (out δ w)
  have hit := active_bound (h:=h) (m:=m) (w:=w) sc sz small p eq (by omega)
    (by omega) le_rfl
  exact b (hit.extend (by unfold h;omega))

#print axioms eliminate
#print axioms rank_bound

end Cerny113

