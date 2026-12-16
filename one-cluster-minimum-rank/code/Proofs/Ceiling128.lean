/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Readings128

/-!
# All minimum-rank outputs carry the same load
-/

@[expose] public section

noncomputable section

namespace Cerny128

open Finset Cerny104 Cerny105 Cerny106 Cerny123 Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {u v w : List A} {p : Q → ℝ} {K : ℝ}
    {H J S : Finset Q} {r i j h d k n : ℕ}

/-- Any first departure can be made upward at no extra length. -/
theorem Reversal.flat (R : Reversal δ p)
    (no : ∀ v : List A, v.length ≤ n → act δ (v++w) p y ≤ act δ w p y)
    (hu : u.length ≤ n) : act δ (u++w) p y = act δ w p y := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have hu' := ih (by simp at hu; omega)
    refine le_antisymm (no _ hu) (le_of_not_gt ?_)
    intro e
    rw [← hu',List.cons_append] at e
    obtain ⟨b,k⟩ := R _ _ _ e
    rw [hu'] at k
    exact k.not_ge (no (b::u) hu)

def Transitive (δ : A → Q → Q) := ∀ x y, ∃ w, run δ w x = y

structure Profile (δ : A → Q → Q) (p : Q → ℝ) (K : ℝ) (r : ℕ) : Prop where
  pos : ∀ x, 0 < p x
  rev : Reversal δ p
  cap : ∀ w y, act δ w p y ≤ K
  final : ∀ w, (out δ w).card = r → ∀ y ∈ out δ w, act δ w p y = K

theorem common [Nonempty Q] (M : Minimum δ r) (T : Transitive δ)
    (hp : ∀ x, 0 < p x) (R : Reversal δ p) : ∃ K, Profile δ p K r := by
  obtain ⟨z⟩ := ‹Nonempty Q›
  obtain ⟨s,hs,hi⟩ := exists_max_image (readings δ p) id ⟨_,reads δ p [] z⟩
  obtain ⟨b,y,rfl⟩ := reading_iff.mp hs
  have bd (w : List A) (x : Q) : act δ w p x ≤ act δ b p y := hi _ (reads δ p w x)
  have hy : y ∈ out δ b := by
    by_contra a
    have h := bd [] z
    rw [act_nil,vacant a] at h
    exact (hp z).not_ge h
  obtain ⟨q,_,rfl⟩ := mem_go.mp hy
  refine ⟨_,hp,R,bd,?_⟩
  intro w hw x hx
  obtain ⟨v,hv⟩ := T x q
  have h : act δ ((w++v)++b) p (run δ b q) = act δ b p (run δ b q) :=
    R.flat (fun _ _ ↦ bd _ _) (le_refl _)
  rw [List.append_assoc] at h
  have e := isolated (M.inj (out_min hw) (v++b)) hx p
  rw [run_cat,Function.comp_apply,hv] at e
  exact e.symm.trans h

namespace Profile

variable (P : Profile δ p K r)
include P

theorem stays (hw : act δ w p y = K) (v : List A) : act δ (v++w) p y = K := by
  rw [← hw]
  exact P.rev.flat (fun _ _ ↦ hw ▸ P.cap _ _) (le_refl _)

theorem ceiling_pos [Nonempty Q] : 0 < K := by
  obtain ⟨x⟩ := ‹Nonempty Q›
  exact (P.pos x).trans_le (by simpa using P.cap [] x)

theorem terminal_invariant (hf : (out δ w).card = r)
    (v : List A) : act δ (v++w) p = act δ w p := by
  funext y
  by_cases hy : y ∈ out δ w
  · exact (P.stays (P.final _ hf _ hy) v).trans (P.final _ hf _ hy).symm
  have h : y ∉ out δ (v++w) := by
    rw [out_append]
    exact fun g ↦ hy (go_sub _ _ _ g)
  rw [vacant h,vacant hy]

theorem total (M : Minimum δ r) : mass p = r * K := by
  obtain ⟨f,hf⟩ := M.hit
  have e := sum_subset (f:=act δ f p) (subset_univ (out δ f))
    (fun _ _ nh ↦ vacant nh p)
  rw [← mass_act δ f p,mass,← e]
  calc
    _ = ∑ _y ∈ out δ f, K := sum_congr rfl (P.final _ hf)
    _ = _ := by rw [sum_const,hf,nsmul_eq_mul]

end Profile

end Cerny128
