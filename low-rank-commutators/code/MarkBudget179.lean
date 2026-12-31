/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkPick179

/-!
# The normalization and actual length of a restarted mixture
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {μ η G : Law A} {σ : ℝ}

theorem eval_fixed (η : Law A) (t : ℝ) : η (fun _ ↦ t) = η 1 * t := by
  have z : (fun _ : List A ↦ t) = t • (1 : List A → ℝ) := by ext; simp
  rw [z,map_smul,smul_eq_mul,mul_comm]

theorem Frame.price (h : Frame μ η G s) (bounded : Bounded η L 5)
    (cg : cost μ ≤ d) (reset : s*d = 5*L) : cost G ≤ d := by
  have q := h.eq (fun u ↦ (u.length:ℝ))
  change weightSum η s * cost G = cost μ + η (fun u ↦ cost (post μ u)) +
    s*(([] : List A).length:ℝ) at q
  simp only [h.base.cost,List.length_nil,Nat.cast_zero,mul_zero,add_zero,eval_add,eval_fixed] at q
  have nn : 0 ≤ η 1 := h.gen.nn fun _ ↦ zero_le_one
  apply le_of_mul_le_mul_left _ h.positive
  rw [q,weightSum]
  change cost μ + (η 1 * cost μ + cost η) ≤ _
  linarith only [bounded.clock,cg,reset,mul_le_mul_of_nonneg_left cg nn]

theorem Ceiling.shift (h : Ceiling δ P p σ τ b B μ) (g : Generated μ)
    (sp : 0 < σ) (tp : 0 < τ) (u w : List A) :
    total δ P (post μ u) (w++p) σ τ ≤ B + 20*b*w.length + 20*b*u.length := by
  have a := h (u++w)
  rw [List.length_append,Nat.cast_add,List.append_assoc] at a
  linarith only [a,total_post δ P g u (w++p) sp tp]

theorem Ceiling.menu (h : Ceiling δ P p σ τ b B μ) (g : Generated μ)
    (sp : 0 < σ) (tp : 0 < τ) (m : Generated η) (w : List A) :
    η (fun u ↦ total δ P (post μ u) (w++p) σ τ) ≤
      η 1*(B+20*b*w.length) + 20*b*cost η := by
  rw [← eval_fixed η (B+20*b*w.length),cost,← eval_mul,← eval_add]
  exact m.mono fun u ↦ h.shift g sp tp u w

theorem Ceiling.all (h : Ceiling δ P p σ τ b B μ) (g : Generated μ)
    (sp : 0 < σ) (tp : 0 < τ) (m : Generated η) (w : List A)
    (anc : Ceiling δ P p σ τ b (10*b*p.length) (atom [])) (sl : 0 ≤ s) :
    mixeval μ η s (fun ν ↦ total δ P ν (w++p) σ τ) ≤
      weightSum η s*(B+20*b*w.length) + 20*b*cost η + s*(10*b*p.length-B) := by
  rw [mixeq,weightSum]
  linarith only [h w,h.menu g sp tp m w,mul_le_mul_of_nonneg_left (anc w) sl]

#print axioms Ceiling.all
#print axioms Frame.price

end Cerny179.Mark
