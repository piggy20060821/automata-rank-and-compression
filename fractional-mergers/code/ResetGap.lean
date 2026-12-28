/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import MinimumCover

/-!
# The supremum of the ratios over finite automata
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

/-- With the flag set, the alphabet has exactly two letters and the action
is strongly connected. Otherwise the finite alphabet is arbitrary. -/
def spectrum (binaryOnly : Bool) (n k : ℕ) : Set ℝ :=
  {r | ∃ (Q A : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype A)
    (δ : A → Q → Q),
    Fintype.card Q = n ∧ Sync δ ∧
    (binaryOnly = true → ∃ e : Bool ≃ A, Strong (fun b ↦ δ (e b))) ∧
    r = (shortest δ:ℝ)/cost δ k}

def G (b : Bool) (n k : ℕ) : ℝ := sSup (spectrum b n k)

variable {k n : ℕ} {l u c : ℝ} {K : ℕ → ℕ} {S : ℕ → ℝ}

theorem witness_member (b : Bool) (h : Witness n k l)
    (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ∃ r ∈ spectrum b n k, l ≤ r := by
  obtain ⟨Q,I,f,g,h,δ,w,p,num,con,cov,pos,rs,slow⟩ := h
  have s : Sync δ := rs
  have cp : 0 < cost δ k := one_pos.trans_le (cost_bounds s hk (by omega)).1
  obtain ⟨v,hv,eq⟩ := s.short
  have bound := slow v hv
  rw [eq] at bound
  refine ⟨_,⟨Q,Bool,f,g,inferInstance,δ,num,s,fun _ ↦ ⟨Equiv.refl Bool,con⟩,rfl⟩,?_⟩
  exact ((le_div_iff₀ pos).mpr bound).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) cp (cost_le (feasible cov)))

theorem universal_cap (b : Bool) (h : Upper n k u) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    u ∈ upperBounds (spectrum b n k) := by
  rintro _ ⟨Q,A,f,g,o,δ,num,s,_,rfl⟩
  have cp : 0 < cost δ k := one_pos.trans_le (cost_bounds s hk (by omega)).1
  exact (div_le_iff₀ cp).mpr (limit_upper h num s)

theorem bracket (b : Bool) (lo : Witness n k l) (up : Upper n k u)
    (hk : 2 ≤ k) (hn : 2 ≤ n) :
    l ≤ G b n k ∧ G b n k ≤ u := by
  obtain ⟨r,hr,e⟩ := witness_member b lo hk hn
  have cap := universal_cap b up hk hn
  exact ⟨e.trans (le_csSup ⟨u,cap⟩ hr),csSup_le ⟨r,hr⟩ (fun _ hx ↦ cap hx)⟩

theorem G_endpoint (b : Bool) (hn : 2 ≤ n) : G b n n = 1 := by
  obtain ⟨le,ge⟩ := bracket b (basic_witness hn n) (all_upper hn) hn hn
  exact ge.antisymm le

theorem Sharp.tends (h : Sharp K c S) (b : Bool) (hp : ∀ᶠ n in atTop, 0 < S n)
    (hk : ∀ᶠ n in atTop, 2 ≤ K n) :
    Tendsto (fun n ↦ G b n (K n) / S n) atTop (𝓝 c) := by
  have both (l u : ℝ) (lp : 0 < l) (lc : l < c) (cu : c < u) :
      ∀ᶠ n in atTop, l ≤ G b n (K n) / S n ∧ G b n (K n) / S n ≤ u := by
    filter_upwards [eventually_ge_atTop (2:ℕ),hk,hp,h.2 l u lp lc cu] with n hn k2 sp e
    rw [le_div_iff₀ sp,div_le_iff₀ sp]
    exact bracket b e.1 e.2 k2 hn
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨l,left,right⟩ := exists_between (max_lt ha h.1)
    have g := both l (c+1) ((le_max_right _ _).trans_lt left) right (by linarith)
    exact g.mono fun _ he ↦ ((le_max_left _ _).trans_lt left).trans_le he.1
  intro a ha
  obtain ⟨u,left,right⟩ := exists_between ha
  have g := both (c/2) u (half_pos h.1) (half_lt_self h.1) left
  exact g.mono fun _ he ↦ he.2.trans_lt right

#print axioms G_endpoint
#print axioms Sharp.tends

end Limit
end Cerny195
