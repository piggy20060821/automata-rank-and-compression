/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PhysicalLaw178

/-!
# Keeping one copy of each actual endpoint
-/

@[expose] public section

noncomputable section

namespace Cerny178.Physical

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

/-- A finite nonnegative law of total weight c and total length cost at most
d. All leaves start from one fixed image P, counting each actual endpoint once. -/
inductive Orbit (δ : A → Q → Q) (P : Finset Q) : ℝ → ℝ → (Q → ℝ) → Prop where
  | zero : Orbit δ P 0 0 0
  | play (u : List A) : Orbit δ P 1 u.length (ones (go δ P u))
  | scale {c d : ℝ} {f : Q → ℝ} (a : ℝ) (nn : 0 ≤ a) (law : Orbit δ P c d f) :
      Orbit δ P (a*c) (a*d) (a • f)
  | add {c d a b : ℝ} {f g : Q → ℝ} (left : Orbit δ P c d f) (right : Orbit δ P a b g) :
      Orbit δ P (c+a) (d+b) (f+g)
  | raise {c d b : ℝ} {f : Q → ℝ} (law : Orbit δ P c d f) (le : d ≤ b) :
      Orbit δ P c b f


theorem Orbit.info (h : Orbit δ P c d f) (guard : Hard δ P γ) (gp : 0 ≤ γ) :
    0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ f ∧ mass f ≤ c*P.card ∧
      c*P.card ≤ mass f + γ*d := by
  induction h with
  | zero => simp [mass]
  | play u =>
    refine ⟨zero_le_one,Nat.cast_nonneg _,ones_nonneg _,?_,?_⟩
    · rw [mass_ones,one_mul]
      exact Nat.cast_le.mpr (go_le ..)
    rw [mass_ones,one_mul]
    linarith only [guard u]
  | scale a nn _ ih =>
    refine ⟨mul_nonneg nn ih.1,mul_nonneg nn ih.2.1,smul_nonneg nn ih.2.2.1,?_,?_⟩
    · rw [mass_smul,mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2.2.2.1 nn
    rw [mass_smul]
    linarith only [mul_le_mul_of_nonneg_left ih.2.2.2.2 nn]
  | add _ _ l r =>
    refine ⟨add_nonneg l.1 r.1,add_nonneg l.2.1 r.2.1,add_nonneg l.2.2.1 r.2.2.1,?_,?_⟩
    · rw [mass_add,add_mul]
      exact add_le_add l.2.2.2.1 r.2.2.2.1
    rw [mass_add]
    linarith only [l.2.2.2.2,r.2.2.2.2]
  | raise _ le ih =>
    exact ⟨ih.1,ih.2.1.trans le,ih.2.2.1,ih.2.2.2.1,
      ih.2.2.2.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left le gp) _)⟩

theorem ones_move (δ : A → Q → Q) (P : Finset Q) (u : List A) :
    ones (go δ P u) ≤ act δ u (ones P) := by
  intro y
  by_cases yy : y ∈ go δ P u
  · obtain ⟨x,m,e⟩ := mem_go.mp yy
    have c : 0 < (sources δ P u {y}).card :=
      card_pos.mpr ⟨x,mem_sources.mpr ⟨m,mem_singleton.mpr e⟩⟩
    have h := count_sources δ P {y} u
    rw [sum_singleton] at h
    have a : 1 ≤ act δ u (ones P) y := by
      rw [h]
      exact_mod_cast (show 1 ≤ (sources δ P u {y}).card by omega)
    rw [ones,ite_eq_left yy]
    exact a
  rw [ones,ite_eq_right yy]
  exact act_nonneg _ _ (ones_nonneg P) _

theorem Orbit.follow (h : Orbit δ P c d f) (u : List A) :
    ∃ g, Orbit δ P c (d+c*u.length) g ∧ g ≤ act δ u f := by
  induction h with
  | zero => exact ⟨0,by simpa using Orbit.zero (δ:=δ) (P:=P),by simp⟩
  | play w =>
    rw [one_mul,← Nat.cast_add,← List.length_append]
    exact ⟨_,Orbit.play (w++u),by rw [go_append];exact ones_move δ (go δ P w) u⟩
  | scale a nn _ ih =>
    obtain ⟨g,b,le⟩ := ih
    rw [map_smul,mul_assoc,← mul_add]
    exact ⟨_,Orbit.scale a nn b,smul_le_smul_of_nonneg_left le nn⟩
  | @add c d a b _ _ _ _ l r =>
    obtain ⟨g,hg,lg⟩ := l
    obtain ⟨h,hh,lh⟩ := r
    rw [map_add,show d+b+(c+a)*u.length = d+c*u.length+(b+a*u.length) by ring]
    exact ⟨_,hg.add hh,add_le_add lg lh⟩
  | raise _ le ih =>
    obtain ⟨g,b,l⟩ := ih
    exact ⟨_,b.raise (add_le_add_left le _),l⟩

theorem Orbit.discount (h : Orbit δ P 1 d f) (rl : 0 ≤ ρ) (ru : ρ ≤ 1)
    (hl : 1 ≤ B*(1-ρ)) (u : List A) :
    ∃ g, Orbit δ P 1 (d+B) g ∧ g ≤ moved δ ρ f u := by
  obtain ⟨g,b,le⟩ := h.follow u
  have h₁ := Orbit.scale _ (sub_nonneg.mpr (pow_le_one₀ rl ru (n:=u.length))) h
  have h₂ := Orbit.scale _ (pow_nonneg rl u.length) b
  have h₃ := h₁.add h₂
  simp only [one_mul,mul_one,sub_add_cancel] at h₃
  exact ⟨_,h₃.raise (by linarith only [time_bound rl ru hl u.length]),
    add_le_add_right (smul_le_smul_of_nonneg_left le (pow_nonneg rl _)) _⟩

omit [Fintype Q] in
theorem Orbit.batch {I : Type*} (R : Finset I) (w : I → ℝ) (g : I → Q → ℝ)
    (nn : ∀ i ∈ R, 0 ≤ w i) (good : ∀ i ∈ R, Orbit δ P 1 d (g i)) :
    Orbit δ P (∑ i ∈ R, w i) ((∑ i ∈ R, w i)*d) (∑ i ∈ R, w i • g i) := by
  induction R using Finset.induction_on with
  | empty => simp only [sum_empty,zero_mul];exact Orbit.zero
  | @insert i R hi ih =>
    rw [sum_insert hi,sum_insert hi,add_mul]
    have one := Orbit.scale _ (nn i (mem_insert_self ..)) (good i (mem_insert_self ..))
    rw [mul_one] at one
    exact one.add (ih (fun j m ↦ nn _ (mem_insert_of_mem m))
      (fun j m ↦ good _ (mem_insert_of_mem m)))

#print axioms Orbit.discount
#print axioms Orbit.batch

end Cerny178.Physical
