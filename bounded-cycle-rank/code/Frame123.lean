/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Prior123

/-!
# A basis of actual transported priors with total cost at most n choose two
-/

@[expose] public section

noncomputable section

namespace Cerny123

open Finset Cerny104 Cerny105

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t : ℝ}

open Module

variable {S T : Finset (List A)}

def rows (δ : A → Q → Q) (f : Q → ℝ) (S : Finset (List A)) :=
  Submodule.span ℝ ((fun v ↦ act δ v f) '' (S : Set (List A)))

theorem in_rows (δ : A → Q → Q) (f : Q → ℝ) (m : u ∈ S) :
    act δ u f ∈ rows δ f S := Submodule.subset_span ⟨_,m,rfl⟩

theorem stable (h : ∀ u ∈ S, ∀ j : A, act δ (u++[j]) f ∈ rows δ f S) (e : [] ∈ S)
    (w : List A) : act δ w f ∈ rows δ f S := by
  induction w using List.reverseRecOn with
  | nil => exact in_rows δ f e
  | append_singleton v a ih =>
    have l : rows δ f S ≤ (rows δ f S).comap (act δ [a]) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,m,rfl⟩
      change act δ [a] (act δ u f) ∈ rows δ f S
      rw [← act_cat]
      exact h u m a
    rw [act_cat]
    exact l ih

structure Frame (δ : A → Q → Q) (f : Q → ℝ) (S : Finset (List A)) : Prop where
  sees : ∀ v : List A, act δ v f ∈ rows δ f S
  size : S.card ≤ Fintype.card Q
  cost : 2 * (∑ w ∈ S, w.length) + S.card ≤ S.card^2

private theorem build (e : [] ∈ S) (li : S.card ≤ finrank ℝ (rows δ f S))
    (l : ∀ u ∈ S, List.length u < S.card) (p : 2*(∑ u ∈ S, u.length) + S.card ≤ S.card^2)
    {r : ℕ} (b : Fintype.card Q ≤ S.card + r) : ∃ T, Frame δ f T := by
  classical
  induction r generalizing S with
  | zero =>
    have le := Submodule.finrank_le (rows δ f S)
    rw [finrank_pi] at le
    have eq : rows δ f S = ⊤ := by
      by_contra nt
      have lt := Submodule.finrank_lt nt
      rw [finrank_pi] at lt
      omega
    exact ⟨S,fun v ↦ by rw [eq]; trivial,li.trans le,p⟩
  | succ r ih =>
    by_cases h : ∀ u ∈ S, ∀ j : A, act δ (u++[j]) f ∈ rows δ f S
    · have le := Submodule.finrank_le (rows δ f S)
      rw [finrank_pi] at le
      exact ⟨S,stable h e,li.trans le,p⟩
    push Not at h
    obtain ⟨u,m,j,d⟩ := h
    let a := u++[j]
    have x : a ∉ S := fun h ↦ d (in_rows δ f h)
    have l' : a.length ≤ S.card := by simpa [a] using l u m
    have lt : rows δ f S < rows δ f (insert a S) := by
      constructor
      · apply Submodule.span_le.mpr
        rintro _ ⟨w,q,rfl⟩
        exact in_rows δ f (mem_insert_of_mem q)
      exact fun h ↦ d (h (in_rows δ f (mem_insert_self a S)))
    have q := Submodule.finrank_lt_finrank_of_lt lt
    apply ih (S:=insert a S)
    · exact mem_insert_of_mem e
    · rw [card_insert_of_notMem x]; omega
    · intro v mv
      rw [card_insert_of_notMem x]
      rcases mem_insert.mp mv with rfl|o
      · omega
      exact (l _ o).trans (Nat.lt_succ_self _)
    · rw [sum_insert x,card_insert_of_notMem x]
      nlinarith
    rw [card_insert_of_notMem x]; omega

theorem has_frame (δ : A → Q → Q) (f : Q → ℝ) : ∃ S, Frame δ f S := by
  classical
  by_cases h : f = 0
  · exact ⟨∅,by simp [h],by simp,by simp⟩
  have l : (⊥ : Submodule ℝ (Q → ℝ)) < rows δ f {[]} := by
    refine ⟨bot_le,fun q ↦ h ?_⟩
    have t := q (in_rows δ f (mem_singleton_self ([] : List A)))
    simpa using t
  have p := Submodule.finrank_lt_finrank_of_lt l
  rw [finrank_bot] at p
  apply build (S:={[]}) (r:=Fintype.card Q)
  · simp
  · simp only [card_singleton]; omega
  · simp
  · simp
  omega

theorem Frame.total (h : Frame δ f S) :
    (∑ v ∈ S, v.length) ≤ (Fintype.card Q).choose 2 := by
  have p := h.cost
  refine le_trans ?_ (Nat.choose_le_choose _ h.size)
  rw [Nat.choose_two_right]
  by_cases e : S.card = 0
  · simp_all
  have a : S.card*(S.card-1)+S.card=S.card^2 := by
    rw [Nat.mul_sub, Nat.mul_one, sq,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
  omega

def test (δ : A → Q → Q) (f : Q → ℝ) (w : List A) (x : Q) : (Q → ℝ) →ₗ[ℝ] ℝ where
  toFun g := mass f * act δ w g x - mass g * act δ w f x
  map_add' g d := by rw [map_add,Pi.add_apply,mass_add]; ring
  map_smul' a g := by
    simp only [mass_smul,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem Frame.detect (H : Frame δ f S) (mf : 0 < mass f) (w : List A) (x : Q)
    (p : ∀ u ∈ S, act δ (u++w) f x = act δ w f x) (v : List A) :
    act δ (v++w) f x = act δ w f x := by
  have l : rows δ f S ≤ LinearMap.ker (test δ f w x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,m,rfl⟩
    change mass f * act δ w (act δ u f) x - mass (act δ u f) * act δ w f x = 0
    rw [← act_cat,p _ m,mass_act,sub_self]
  have a : mass f * act δ w (act δ v f) x - mass (act δ v f) * act δ w f x = 0 :=
    l (H.sees v)
  rw [mass_act,← act_cat] at a
  exact mul_left_cancel₀ mf.ne' (sub_eq_zero.mp a)

#print axioms has_frame

end Cerny123
