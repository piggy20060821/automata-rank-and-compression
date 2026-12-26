/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RigidWindow156

/-!
# The first compulsory point with a partner forces a short omission
-/

@[expose] public section

noncomputable section

namespace Cerny156.Rigid

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Finset Q → Prop} {W B Y : Finset Q} {a b x y z : Q} {u p v q w : List A}
  {h j k L H M U t s c d n r : ℕ}

variable {m : ℕ}

theorem triangle_free (sc : TransitiveAction δ) (must : holds δ W U)
    (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (km : 64*r ≤ k) (mn : Fintype.card Q < 2^m)
    (mc : Fintype.card Q ≤ M) (money : frameBudget r k M ≤ U)
    (no : ∀ y, ¬ Clash δ 𝒞 (graphBudget (Fintype.card Q) k m M h U) y y)
    (pair : 𝒞 {a,b})
    (pl : p.length ≤ M) (ix : x ∈ forced δ W p) (iy : y ∈ forced δ W p)
    (iz : z ∈ forced δ W p) (xy : y ∈ net δ 𝒞 h x)
    (xz : z ∈ net δ 𝒞 h x) (yz : z ∈ net δ 𝒞 h y) : False := by
  have nw : W.Nonempty := by
    obtain ⟨_, _, e⟩ := mem_forced.mp ix
    obtain ⟨v, i, _⟩ := mem_go.mp e
    exact ⟨v, i⟩
  have st := (card_pos.mpr (show (forced δ W p ∩ net δ 𝒞 h x).Nonempty from
    ⟨y, mem_inter.mpr ⟨iy, xy⟩⟩)).trans_le (near_peak pl ix le_rfl)
  obtain ⟨c, H, L, d, ml, hl, ll, g⟩ := choose_span sc must nw density km mn mc money st
  have clear (y : Q) (e : Clash δ 𝒞 L y y) : False :=
    no y (edge.mp (net_mono ll _ (edge.mpr ⟨e, e⟩))).1
  exact g.triangle sc must nw rp density clear pair (pl.trans ml) ix iy iz
    (net_mono hl _ xy) (net_mono hl _ xz) (net_mono hl _ yz)

theorem clash_of_merger (𝒞 : Finset Q → Prop) (xy : x ≠ y)
    (e : run δ p x = run δ p y) (l : p.length ≤ h) :
    y ∈ net δ 𝒞 h x := by
  have i : run δ p y ∈ around δ 𝒞 0 (run δ p x) := mem_insert.mpr (.inl e.symm)
  exact (mem_insert.mp (around_lift i (by omega : 0+p.length ≤ h))).resolve_left
    (Ne.symm xy)

/-- A merger involving a member of W gives an actual three-point witness.
The only graph used at this stage is the ordinary merger graph. -/
theorem make_triangle (sc : TransitiveAction δ) (must : holds δ W U)
    (ix : x ∈ W) (xy : x ≠ y) (e : run δ p x = run δ p y)
    (budget : 2 * (p.length + Fintype.card Q) ≤ U) :
    ∃ (q w : List A) (z : Q), q.length ≤ p.length + 2*Fintype.card Q ∧
      w.length ≤ 2*(p.length + Fintype.card Q) ∧
      x ∈ forced δ W q ∧ y ∈ forced δ W q ∧ z ∈ forced δ W q ∧
      z ≠ x ∧ z ≠ y ∧ run δ w x = run δ w y ∧ run δ w x = run δ w z := by
  obtain ⟨u, ul, eq⟩ := sc.short (run δ p y) y
  let g := p ++ u
  have gx : run δ g x = y := by unfold g; rw [run_cat, Function.comp_apply, e, eq]
  have gy : run δ g y = y := by unfold g; rw [run_cat, Function.comp_apply, eq]
  have gl : g.length ≤ p.length + Fintype.card Q := by
    unfold g; rw [List.length_append]; omega
  have gg : (g ++ g).length ≤ 2*(p.length+Fintype.card Q) := by
    rw [List.length_append]; omega
  have xg := must _ (gg.trans budget) ix
  rw [out_append] at xg
  obtain ⟨z, iz, gz⟩ := mem_go.mp xg
  obtain ⟨v, vl, zv⟩ := force_one sc (show W.Nonempty from ⟨x, ix⟩) iz
  have iv : y ∈ forced δ W (v ++ g) :=
    forced_more δ W v g (forced_self δ W g (mem_go.mpr ⟨x, ix, gx⟩))
  refine ⟨v ++ g, g ++ g, z, by rw [List.length_append]; omega, gg,
    forced_root _ _ _ ix, iv, zv, ?_, ?_, ?_, ?_⟩
  · exact fun zz ↦ xy ((gz.symm.trans (congrArg _ zz)).trans gx)
  · exact fun zz ↦ xy ((gz.symm.trans (congrArg _ zz)).trans gy)
  · simp only [run_cat, Function.comp_apply, gx, gy]
  · simp only [run_cat, Function.comp_apply, gx, gy, gz]

/-- The word cost only depends linearly on the partner price and n. The
graph-time hypothesis additionally pays for the logarithmic selection. -/
theorem activation (sc : TransitiveAction δ)
    (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (km : 64*r ≤ k) (mn : Fintype.card Q < 2^m)
    (money : frameBudget r k (p.length + 2*Fintype.card Q) ≤ U)
    (no : ∀ y, ¬ Clash δ 𝒞 (graphBudget (Fintype.card Q) k m
      (p.length + 2*Fintype.card Q) (2*(p.length + Fintype.card Q)) U) y y)
    (pair : 𝒞 {a,b}) (ix : x ∈ W) (xy : x ≠ y) (e : run δ p x = run δ p y) :
    ∃ q : List A, q.length ≤ U ∧ ¬ W ⊆ out δ q := by
  by_contra! all
  have must : holds δ W U := all
  have lo := (frameBudget.lo ..).trans money
  obtain ⟨q,w,z,ql,wl,fx,fy,fz,zx,zy,xw,zw⟩ := make_triangle sc must ix xy e (by omega)
  exact triangle_free sc must rp density km mn (by omega) money no pair ql fx fy fz
    (clash_of_merger _ xy xw wl) (clash_of_merger _ (Ne.symm zx) zw wl)
    (clash_of_merger _ (Ne.symm zy) (xw.symm.trans zw) wl)

#print axioms triangle_free
#print axioms make_triangle
#print axioms activation

end Cerny156.Rigid
