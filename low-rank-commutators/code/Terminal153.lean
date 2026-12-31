/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Play152
public import Pairs151

/-!
# A missed fibre forces one simultaneous hit within the ordered pair bound
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny114 Cerny116 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}


theorem pair_hit (sc : TransitiveAction δ) (ne : S.Nonempty)
    (e : run δ v x = run δ v y) :
    ∃ w : List A, w.length ≤ Fintype.card Q * Fintype.card Q ∧
      x ∈ inv δ S w ∧ y ∈ inv δ S w := by
  obtain ⟨u,_,c⟩ := Cerny149.cover sc ne (run δ v x)
  let R := ball (bothAction δ) {(x,y)} (Fintype.card Q * Fintype.card Q)
  have b := card_le_univ R
  rw [Fintype.card_prod] at b
  have h : (run δ u (run δ v x),run δ u (run δ v x)) ∈ R := by
    apply ball_stop (Subset.refl R) (by rw [card_singleton]; omega)
    apply mem_forward.mpr
    exact ⟨v++u,mem_go.mpr ⟨_,mem_singleton_self _,
      by rw [run_both,run_cat,Function.comp_apply,Function.comp_apply,e]⟩⟩
  obtain ⟨w,l,a⟩ := ball_point.mp h
  rw [run_both,Prod.mk.injEq] at a
  rw [Cerny149.mem_inv] at c
  exact ⟨w,l,Cerny149.mem_inv.mpr (a.1.symm ▸ c),
    Cerny149.mem_inv.mpr (a.2.symm ▸ c)⟩

theorem bottom_hits (δ : A → Q → Q) (w : List A) (x : Q) :
    ∃ y ∈ out δ w, ∃ t : List A, run δ t x = run δ t y := by
  obtain ⟨t,c⟩ := bottom_exists δ
  have e := eq_of_subset_of_card_le (left_sub δ w t) (c (w++t))
  have m : run δ t x ∈ out δ (w++t) := by
    rw [e]
    exact in_range.mpr ⟨x,rfl⟩
  rw [out_append] at m
  obtain ⟨y,h,u⟩ := mem_go.mp m
  exact ⟨y,h,t,u.symm⟩

theorem essential_of_alone (sc : TransitiveAction δ) (ne : S.Nonempty)
    (fib : ∀ y, run δ w y = x → y ∈ S)
    (alone : ∀ ⦃t⦄, t.length ≤ Fintype.card Q * Fintype.card Q →
      x ∈ inv δ S t → ∀ y ∈ out δ w, y ∈ inv δ S t → y = x) :
    Essential δ S := by
  intro u
  obtain ⟨y,m,v,e⟩ := bottom_hits δ (u++w) x
  obtain ⟨t,b,h,j⟩ := pair_hit sc ne e
  obtain rfl := alone b h _ (left_sub δ u w m) j
  obtain ⟨z,k⟩ := in_range.mp m
  rw [run_cat,Function.comp_apply] at k
  exact ⟨z,fib _ k⟩

#print axioms essential_of_alone

end Cerny153
