/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Witness166
public import Mathlib.Data.Fintype.Card

/-!
# Only one row can be split by a clock shift
-/

@[expose] public section

namespace Cerny166.Pressure

open Finset
open scoped Classical

variable {V m : ℕ}

def row (V : ℕ) (x : Fin m) := univ.filter (fun y : Fin m ↦ y.val / V = x.val / V)

theorem row_card (hv : 0 < V) (hm : m = V * V) (x : Fin m) : (row V x).card = V := by
  have hq : x.val / V < V := (Nat.div_lt_iff_lt_mul hv).mpr (hm ▸ x.isLt)
  refine Eq.trans ?_ (show (univ : Finset (Fin V)).card = V by simp)
  refine card_bij (fun y _ ↦ (⟨y.val % V, Nat.mod_lt _ hv⟩ : Fin V))
    (fun _ _ ↦ mem_univ _) ?_ ?_
  · intro y hy z hz he
    have he' : y.val % V = z.val % V := congrArg Fin.val he
    have hy' := (mem_filter.mp hy).2
    have hz' := (mem_filter.mp hz).2
    apply Fin.ext
    calc
      _ = y.val % V + V * (y.val / V) := (Nat.mod_add_div _ _).symm
      _ = z.val % V + V * (z.val / V) := by rw [he', hy', hz']
      _ = _ := Nat.mod_add_div _ _
  · intro z _
    have hlt : z.val + V * (x.val / V) < m := by
      have hs := Nat.mul_le_mul_left V (show x.val / V + 1 ≤ V from hq)
      rw [Nat.mul_add, Nat.mul_one] at hs
      omega
    refine ⟨⟨_, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext ?_⟩
    · show (z.val + V * (x.val / V)) / V = x.val / V
      rw [Nat.add_mul_div_left _ _ hv, Nat.div_eq_of_lt z.isLt, Nat.zero_add]
    · show (z.val + V * (x.val / V)) % V = z.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.isLt]

private theorem straddle {x y c : ℕ} (h : x / V = y / V)
    (hc : ¬ (x < c ↔ y < c)) : x / V = c / V := by
  by_cases hx : x < c
  · have hy : c ≤ y := by omega
    exact le_antisymm (Nat.div_le_div_right hx.le)
      ((Nat.div_le_div_right hy).trans h.ge)
  · have hy : y < c := by omega
    exact le_antisymm (h.le.trans (Nat.div_le_div_right hy.le))
      (Nat.div_le_div_right (by omega))

theorem unclear_row (u : Fin (20 * m)) (x : Fin m) (hx : ¬ Clear V u x) :
    x.val / V = (if u.val ≤ 18 * m then m + u.val - 18 * m else u.val - 18 * m) / V := by
  unfold Clear at hx
  obtain ⟨w, hw⟩ := not_forall.mp hx
  have he : w.val / V = x.val / V := of_not_not (fun hn ↦ hw (fun h ↦ (hn h).elim))
  have hd : ¬ (Reads u w ↔ Reads u x) := fun h ↦ hw (fun _ ↦ h)
  unfold Reads at hd
  by_cases ht : u.val ≤ 18 * m
  · simp only [ht, ite_true] at hd ⊢
    exact he.symm.trans (straddle he hd)
  · simp only [ht, ite_false] at hd ⊢
    exact he.symm.trans (straddle he (by omega))

theorem unclear_card_one (hv : 0 < V) (hm : m = V * V) (u : Fin (20 * m)) :
    (univ.filter (fun z : Fin m ↦ ¬ Clear V u z)).card ≤ V := by
  let s := univ.filter (fun z : Fin m ↦ ¬ Clear V u z)
  change s.card ≤ V
  rcases eq_empty_or_nonempty s with h | ⟨x, hx⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  · refine (card_le_card (show s ⊆ row V x from ?_)).trans (row_card hv hm x).le
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (unclear_row u z (mem_filter.mp hz).2).trans
      (unclear_row u x (mem_filter.mp hx).2).symm⟩

theorem unclear_card (hv : 0 < V) (hm : m = V * V) (u : Fin (20 * m)) :
    (univ.filter (fun z : Fin m ↦ ¬ Clear V u z)).card ≤ 2 * V :=
  (unclear_card_one hv hm u).trans (by omega)

#print axioms row_card
#print axioms unclear_card_one

end Cerny166.Pressure
