/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GaugeWindow157
public import BlockBasis157

/-!
# Triangle exclusion in a marked set for a monotone transport law
-/

@[expose] public section

noncomputable section

namespace Cerny157.Gauge

open Cerny156.Rigid (holds forced_app force_point access force_one frameBudget graphBudget doubling slow)

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Law δ} {W B Y : Finset Q} {a b x y z : Q} {u p v q w : List A}
  {h j k L H M U t s c d n r : ℕ}

variable {m : ℕ}

theorem triangle_free (sc : TransitiveAction δ) (must : holds δ W U)
    (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (km : 64*r ≤ k) (mn : Fintype.card Q < 2^m)
    (mc : Fintype.card Q ≤ M) (money : frameBudget r k M ≤ U)
    (no : ∀ y, ¬ 𝒞.rel (graphBudget (Fintype.card Q) k m M h U) y y)
    (pair : Link 𝒞 a b)
    (pl : p.length ≤ M) (ix : x ∈ forced δ W p) (iy : y ∈ forced δ W p)
    (iz : z ∈ forced δ W p) (xy : y ∈ adj δ 𝒞 h x)
    (xz : z ∈ adj δ 𝒞 h x) (yz : z ∈ adj δ 𝒞 h y) : False := by
  have nw : W.Nonempty := by
    obtain ⟨_, _, e⟩ := mem_forced.mp ix
    obtain ⟨v, i, _⟩ := mem_go.mp e
    exact ⟨v, i⟩
  have st := (card_pos.mpr (show (forced δ W p ∩ adj δ 𝒞 h x).Nonempty from
    ⟨y, mem_inter.mpr ⟨iy, xy⟩⟩)).trans_le (near_peak pl ix le_rfl)
  obtain ⟨c, H, L, d, ml, hl, ll, g⟩ := choose_span sc must nw density km mn mc money st
  have clear (y : Q) (e : 𝒞.rel L y y) : False :=
    no y (𝒞.mono ll e)
  exact g.triangle sc must nw rp density clear pair (pl.trans ml) ix iy iz
    (adj_mono hl _ xy) (adj_mono hl _ xz) (adj_mono hl _ yz)

open Cerny156.Rigid (Mutual clear_diagonal)

theorem physical_triangle (sc : TransitiveAction δ) (must : holds δ W U)
    (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (km : 64*r ≤ k) (mn : Fintype.card Q < 2^m)
    (money : frameBudget r k (3*Fintype.card Q) ≤ U)
    {Tests : Finset Q → Prop} (win : Window δ Tests h L) (pair : Tests {a,b})
    (pin : Held δ h v x)
    (time : v.length + (Fintype.card Q-1) +
      graphBudget (Fintype.card Q) k m (3*Fintype.card Q) M U ≤ L) :
    Block.NoTri δ h L M W := by
  intro w wl i hi j hj l hl ij il jl
  exact triangle_free (𝒞:=physical win) (h:=M) sc must rp density km mn (by omega) money
    (clear_diagonal sc pin time) (physical_link win pair) wl hi hj hl
    (member.mpr ij) (member.mpr il) (member.mpr jl)

#print axioms physical_triangle
#print axioms triangle_free

end Cerny157.Gauge
