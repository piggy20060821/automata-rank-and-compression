/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import OddSimple104
public import Probe104

/-!
# The linear action on each pair of noncentral coordinates
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset Augmentation

namespace OddTable

variable {d : ℕ} [NeZero d] {K : Type*} [Field K]

abbrev Vec (d : ℕ) (K : Type*) [Field K] := V (Q d) K

theorem move_value (v : Vec d K) (i j : Fin d) (c : Bool) :
    (action K (rot i) v).val (some (j,c)) = v.val (some (j-i,c)) := by
  rw [action_apply]
  have e : rot i (some (j-i,c)) = some (j,c) := by simp [rot]
  have rule (y : Q d) : rot i y = some (j,c) ↔ y = some (j-i,c) :=
    ⟨fun h ↦ rot_inj i (h.trans e.symm),fun h ↦ h.symm ▸ e⟩
  simp [rule]

theorem fold_value (v : Vec d K) :
    action K fold v =
      v.val (some (0,false)) • diff K (some (1,true)) (some (1,false)) +
      v.val (some (0,true)) • diff K none (some (1,false)) := by
  let F : Q d → Vec d K := fun x ↦ v.val x • diff K (fold x) (fold none)
  have restrict : ∑ x : Q d, F x = ∑ x ∈ ({some (0,false),some (0,true)} : Finset (Q d)), F x := by
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    have t : fold x = fold (none : Q d) := by
      rcases x with _|⟨j,c⟩
      · rfl
      by_cases e : j = 0
      · subst j
        cases c <;> simp at hx
      simp [fold,tag,e]
    simp [F,t]
  calc
    _ = ∑ x : Q d, F x := by
      conv => lhs; rw [← expand v none,map_sum]
      exact sum_congr rfl (fun i _ ↦ by rw [map_smul,action_diff])
    _ = _ := by
      rw [restrict,sum_insert (by simp),sum_singleton]
      rfl

theorem fold_left (v : Vec d K) (i : Fin d) :
    (action K fold v).val (some (i,false)) =
    if i = 1 then -v.val (some (0,false)) - v.val (some (0,true)) else 0 := by
  rw [fold_value]
  by_cases e : i=1
  · subst i
    simp [sub_eq_add_neg]
  simp [e,Ne.symm e]

theorem fold_right (v : Vec d K) (i : Fin d) :
    (action K fold v).val (some (i,true)) =
    if i = 1 then v.val (some (0,false)) else 0 := by
  rw [fold_value]
  by_cases e : i=1
  · subst i
    simp
  simp [e,Ne.symm e]

theorem fold_zero (v : Vec d K) (h : action K fold v = 0) :
    v.val (some (0,false)) = 0 ∧ v.val (some (0,true)) = 0 := by
  have l := fold_left v 1
  have r := fold_right v 1
  rw [h,ite_eq_left rfl,Submodule.coe_zero,Pi.zero_apply] at r l
  exact ⟨r.symm, by simpa [← r] using l.symm⟩

theorem fold_square (hd : 2 ≤ d) (v : Vec d K) :
    action K fold (action K fold v) = 0 := by
  have e := (one_ne hd).symm
  rw [fold_value (action K fold v),fold_left,fold_right,ite_eq_right e,ite_eq_right e,
    zero_smul,zero_smul,zero_add]

theorem eigen_rot {v : Vec d K} (e : ∃ c : K, action K (rot 1) v = c • v)
    (i : Fin d) : ∃ c : K, action K (rot i) v = c • v := by
  obtain ⟨c,eq⟩ := e
  have p (n : ℕ) : ∃ k : K, action K (run (δ d) (List.replicate n false)) v = k • v := by
    induction n with
    | zero =>
      refine ⟨1,?_⟩
      rw [one_smul]
      apply Subtype.ext
      funext z
      simp [action_apply]
      rw [sum_eq_single z]
      · simp
      · intro y _ e
        simp [e]
      simp
    | succ n ih =>
      obtain ⟨k,h⟩ := ih
      refine ⟨c*k,?_⟩
      rw [List.replicate_succ]
      change action K (run (δ d) (List.replicate n false) ∘ rot 1) v = _
      rw [action_comp,eq,map_smul,h,mul_smul]
  have h := p i.val
  rw [show run (δ d) (List.replicate i.val false) = rot i from funext (rot_reach i)] at h
  exact h

theorem no_line (hd : 2 ≤ d) (v : Vec d K)
    (e : ∀ a : Bool, ∃ c : K, action K (δ d a) v = c • v) : v = 0 := by
  obtain ⟨c,h⟩ := e true
  change action K fold v = c • v at h
  have zero : action K fold v = 0 := by
    have s := fold_square hd v
    rw [h,map_smul] at s
    rcases smul_eq_zero.mp s with z|z
    · rw [h,z,zero_smul]
    exact z
  have away (x : Q d) (hx : x ≠ none) : v.val x = 0 := by
    rcases x with _|⟨i,b⟩
    · exact (hx rfl).elim
    obtain ⟨k,a⟩ := eigen_rot (v := v) (e false) (-i)
    have z := fold_zero (action K (rot (-i)) v)
      (by rw [a,map_smul,zero,smul_zero])
    rw [move_value,move_value,sub_neg_eq_add,zero_add] at z
    cases b
    · exact z.1
    exact z.2
  have j := total v
  rw [sum_eq_single none (fun x _ hx ↦ away x hx) (by simp)] at j
  apply Subtype.ext
  funext x
  by_cases u : x = none
  · exact u.symm ▸ j
  exact away x u

end OddTable

end Cerny104
