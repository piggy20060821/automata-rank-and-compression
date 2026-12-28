/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pure195

/-!
# Optimizing an arbitrary subset against genuine words
-/

@[expose] public section

noncomputable section

namespace Cerny195

open Finset Cerny104 Cerny105 Cerny137
open scoped Classical

namespace Play

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {u v w a : List A} {P R S T : Finset Q} {x y : Q}
    {γ t b c h : ℝ} {p : I → ℝ} {Y : I → Finset Q} {W : I → List A}

def pay (δ : A → Q → Q) (t γ : ℝ) (S : Finset Q) (w : List A) : ℝ :=
  (go δ S w).card - t * S.card + γ * w.length

structure Balance (δ : A → Q → Q) (t γ b : ℝ) (p : I → ℝ) (Y : I → Finset Q)
    (W : I → List A) : Prop where
  law : Law p
  row : ∀ S, avg p (fun i ↦ pay δ t γ S (W i)) ≤ b
  col : ∀ w, b ≤ avg p (fun i ↦ pay δ t γ (Y i) w)

theorem equilibrium [Fintype Q] (δ : A → Q → Q) (t : ℝ) (gp : 0 ≤ γ) :
    ∃ (I : Type uQ) (_f : Fintype I) (p : I → ℝ) (Y : I → Finset Q)
      (W : I → List A) (b : ℝ), Balance δ t γ b p Y W := by
  let D := Set.range (run δ)
  let : Finite D := Set.finite_coe_iff.mpr D.toFinite
  let : Fintype D := Fintype.ofFinite D
  let : Nonempty D := ⟨⟨_,[],rfl⟩⟩
  choose start hs using (fun z : D ↦ z.property : ∀ z : D, ∃ v, run δ v = z.val)
  choose first hf hm using (fun z : D ↦ Cerny123.earliest δ (start z))
  obtain ⟨p,b,hp,h,k⟩ := saddle (fun (S : Finset Q) (z : D) ↦ pay δ t γ S (first z))
  refine ⟨_,_,p,Prod.fst,(fun q ↦ first q.2),b,hp,h,?_⟩
  intro w
  let z : D := ⟨_,w,rfl⟩
  have r : run δ (start z) = run δ w := hs z
  refine (k z).trans (hp.mono (fun q ↦ ?_))
  simp only [pay,go,(hf z).trans r]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hm z w r.symm) gp)

def debit (δ : A → Q → Q) (t γ b : ℝ) (p : I → ℝ) (W : I → List A)
    (S : Finset Q) : ℝ :=
  b - avg p (fun i ↦ pay δ t γ S (W i))

def margin (δ : A → Q → Q) (t γ b : ℝ) (p : I → ℝ) (Y : I → Finset Q)
    (w : List A) : ℝ :=
  avg p (fun i ↦ pay δ t γ (Y i) w) - b

def shrink (δ : A → Q → Q) (S : Finset Q) (a : List A) : ℝ :=
  S.card - ((go δ S a).card : ℝ)

theorem shrink_nn (δ : A → Q → Q) (S : Finset Q) (a : List A) :
    0 ≤ shrink δ S a := sub_nonneg.mpr (by exact_mod_cast go_le δ S a)

namespace Balance

theorem debit_nn (H : Balance δ t γ b p Y W) (S : Finset Q) :
    0 ≤ debit δ t γ b p W S := sub_nonneg.mpr (H.row S)

theorem margin_nn (H : Balance δ t γ b p Y W) (w : List A) :
    0 ≤ margin δ t γ b p Y w := sub_nonneg.mpr (H.col w)

end Balance

#print axioms equilibrium

end Play

end Cerny195
