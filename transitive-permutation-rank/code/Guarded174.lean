/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Meetings174

/-!
# One actual suffix excludes all short odd closed walks on a retained subset
-/

@[expose] public section

noncomputable section

namespace Cerny174.Events

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P X R S C D : Finset Q} {x y z : Q} {p u v w : List A} {n k h j L B T e : ℕ}
    {ρ γ θ ε a b : ℝ} {I : Type*} [Fintype I] {π : I → ℝ} {W : I → List A}
    {Y : I → Finset Q}

omit [Fintype Q] in
/-- Once k labels have merged, their output has no other partner during the remaining
horizon. The labels counted in a fibre are all distinct. -/
theorem Stable.isolation (st : Stable δ π Y θ) (hp : Law π) (pt : 0 ≤ θ)
    (lo : ∀ x ∈ S, a ≤ hit π Y x) (pa : 0 ≤ a)
    (full : k ≤ fibre δ S u x)
    (cheap : 1+θ*((u.length : ℝ)+T) < ((k:ℝ)+1)*a)
    (hy : y ∈ go δ S u) (ne : x ≠ y) : ¬ MeetBy δ T x y := by
  rintro ⟨w,len,eq⟩
  obtain ⟨z,hz,rfl⟩ := mem_go.mp hy
  let F := S.filter fun t ↦ run δ u t = x
  let D := sources δ S (u++w) {run δ w x}
  have sub : F ⊆ D := by
    intro t ht
    obtain ⟨m,e⟩ := mem_filter.mp ht
    exact mem_sources.mpr ⟨m,by simp [run_cat,e]⟩
  have outside : z ∈ D ∧ z ∉ F := by
    refine ⟨mem_sources.mpr ⟨hz,by simp [run_cat,eq]⟩,?_⟩
    exact fun z' ↦ ne (mem_filter.mp z').2.symm
  have q : k+1 ≤ D.card := Nat.lt_of_le_of_lt full
    (card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨z,outside⟩))
  have ka := mul_le_mul_of_nonneg_right
    (show (k:ℝ)+1 ≤ D.card by exact_mod_cast q) pa
  have t := sum_le_sum (s := D) (f := fun _ ↦ a)
    (g := hit π Y) fun x hx ↦ lo x (mem_sources.mp hx).1
  rw [sum_const,nsmul_eq_mul] at t
  have b := st.charge hp S {run δ w x} (u++w)
  rw [card_singleton,Nat.cast_one,List.length_append,Nat.cast_add] at b
  have bd := (ka.trans t).trans b
  linarith only [bd,cheap,mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr len : (w.length : ℝ) ≤ T) pt]

/-- The finite assembled implication from two physical price assumptions to a
short-odd-walk exclusion. Here γ is the inverse price, θ a larger inverse price. -/
theorem guarded [Nonempty Q] (sc : TransitiveAction δ) (frame : P = out δ p)
    (hard : Hard δ X γ) (pos : 0 ≤ γ) (up : γ < θ)
    (pr : 0 ≤ ρ) (bal : (P.card : ℝ) = ρ*X.card)
    (bill : j * mixingCost (Fintype.card Q) = L)
    (keep : ∀ w : List A, w.length ≤ L → P.card ≤ (go δ P (w++p)).card + e)
    (small : (2*(h:ℝ)+1)*(1-2*a+2*θ*T) < 1) :
    ∃ v : List A, (θ-γ)*v.length ≤ γ*(L+p.length : ℕ) ∧
      ∃ S ⊆ out δ (p++v), (1-ρ*a) * (out δ (p++v) \ S).card ≤
          e + P.card/(4:ℝ)^j + ρ * (γ * ((L : ℝ) + p.length + v.length)) ∧
        Reversible (Edge δ S T) ∧ Girth (Edge δ S T) h := by
  subst L
  obtain ⟨I,_,π,W,q⟩ := blend sc frame pr bal j
  obtain ⟨v,cos,st,S,sub,d,lo⟩ := q.retain keep hard pos up a
  refine ⟨v,cos,S,?_,?_,Edge.symm,st.girth q.law (pos.trans up.le) lo small⟩
  · rwa [out_append,← frame]
  rwa [out_append,← frame]

#print axioms Stable.isolation
#print axioms guarded

end Cerny174.Events
