/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import NilReturn104
public import Depth104

/-!
# Jacobson radical differences pass all minimum tests, with the sharp state bound
-/

@[expose] public section

noncomputable section

namespace Cerny104

namespace Layers
open Finset Design Augmentation

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K] [CharZero K]
  {δ : A → Q → Q} {r : ℕ} {a b v f t : List A}

theorem Minimum.compare_live (m : Minimum δ r) (s : Simple δ)
    (ht : rk δ t = r) (hf : rk δ f = r) (rad : ModRad δ K a b)
    {x y : Q} (hx : x ∈ colours (run δ t)) (hy : y ∈ colours (run δ t))
    (ne : run δ (a++f) x ≠ run δ (a++f) y) :
    run δ (a++f) x = run δ (b++f) x := by
  have hi : 1 < rk δ (t++(a++f)) := by
    change 1 < (colours (run δ (t++(a++f)))).card
    rw [colours_cat]
    exact one_lt_card.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,ne⟩
  obtain ⟨w,out,fix,inj⟩ := m.return_map s ht hf hi
  let e := (a++f)++w
  let c := e ++ ((b++f)++w)
  have c_out (i : Q) : run δ c i ∈ colours (run δ t) := by
    dsimp [c]
    rw [run_cat δ e,run_cat δ (b++f)]
    exact out _
  have e_out (i : Q) : run δ e i ∈ colours (run δ t) := by
    dsimp [e]
    rw [run_cat]
    exact out _
  have ee : run δ (e++e) = run δ e := by
    rw [run_cat]
    exact funext fun i ↦ fix _ (e_out i)
  have ec : run δ (c++e) = run δ c := by
    rw [run_cat]
    exact funext fun i ↦ fix _ (c_out i)
  have ce : run δ (e++c) = run δ c := by
    dsimp [c]
    rw [← List.append_assoc,run_cat δ (e++e),ee,← run_cat]
  have cut : ModRad δ K e c := by
    have h := rad.cut e (f++w)
    rw [← List.append_assoc a,← List.append_assoc b] at h
    change ModRad δ K (e++e) c at h
    unfold ModRad at h
    rw [word_eq K ee] at h
    exact h
  have eq := corner_matrix cut ee ec ce
  have ex : run δ e x = x := fix x hx
  have ey : run δ e y = y := fix y hy
  have neq : run δ e x ≠ run δ e y := by rw [ex,ey]; exact fun h ↦ ne (h ▸ rfl)
  have hit := live_matrix eq neq
  dsimp only [c] at hit
  rw [run_cat δ e,Function.comp_apply,ex] at hit
  have inside (a : List A) : run δ (a++f) x ∈ colours (run δ f) := by
    rw [run_cat]; exact mem_colours.mpr ⟨_,rfl⟩
  apply inj (inside a) (inside b)
  have hw : run δ ((a++f)++w) x = run δ ((b++f)++w) x := ex.trans hit
  rw [run_cat δ (a++f),run_cat δ (b++f)] at hw
  exact hw

omit [DecidableEq Q] [Fintype Q] in
theorem compare_all (p q : Q → Q)
    (h : ∀ x y, p x ≠ p y → p x = q x) (g : ∀ x y, q x ≠ q y → q x = p x) :
    Same p q := by
  by_cases t : ∀ x y, p x = p y
  · right
    refine ⟨t,?_⟩
    intro x y
    by_contra ne
    exact ne ((g x y ne).trans ((t x y).trans (g y x (Ne.symm ne)).symm))
  push Not at t
  obtain ⟨x,y,ne⟩ := t
  left
  funext z
  by_cases w : p z = p x
  · exact h z y (fun eq ↦ ne (w.symm.trans eq))
  exact h z x w

theorem Minimum.radical_test (m : Minimum δ r) (s : Simple δ)
    (rad : ModRad δ K a b) : Parallel δ r a b := by
  intro f hf
  let p := action K (run δ (a++f))
  let q := action K (run δ (b++f))
  let E (x y : Q) := ∀ w : List A, p (diff K (run δ w x) (run δ w y)) =
                                      q (diff K (run δ w x) (run δ w y))
  have eq : Equivalence E := by
    refine ⟨fun i w ↦ by simp,?_,?_⟩
    · intro x y h w
      rw [diff_symm (run δ w x),map_neg,map_neg,h w]
    · intro x y z h g w
      rw [← diff_add _ (run δ w y),map_add,map_add,h w,g w]
  have stable : ∀ l x y, E x y → E (δ l x) (δ l y) :=
    fun l _ _ h w ↦ h (l::w)
  obtain ⟨t,ht⟩ := m.occurs
  obtain ⟨x,y,ne⟩ := two.mp (m.lower.trans_eq ht.symm)
  have pair : E (run δ t x) (run δ t y) := by
    intro w
    dsimp only [p,q]
    rw [action_diff,action_diff]
    let i := run δ w (run δ t x)
    let j := run δ w (run δ t y)
    change diff K (run δ (a++f) i) (run δ (a++f) j) =
      diff K (run δ (b++f) i) (run δ (b++f) j)
    by_cases ij : i=j
    · rw [ij,diff_self,diff_self]
    have tc : rk δ (t++w) = r := by
      apply le_antisymm
      · change (colours (run δ (t++w))).card ≤ r
        rw [colours_cat]; exact card_image_le.trans ht.le
      apply m.minimal
      rw [rk,run_cat]
      exact two.mpr ⟨x,y,ij⟩
    have hi : i ∈ colours (run δ (t++w)) := by rw [run_cat];exact mem_colours.mpr ⟨x,rfl⟩
    have hj : j ∈ colours (run δ (t++w)) := by rw [run_cat];exact mem_colours.mpr ⟨y,rfl⟩
    by_cases aeq : run δ (a++f) i = run δ (a++f) j
    · by_cases beq : run δ (b++f) i = run δ (b++f) j
      · rw [aeq,beq,diff_self,diff_self]
      rw [m.compare_live s tc hf rad.symm hi hj beq,
        m.compare_live s tc hf rad.symm hj hi (Ne.symm beq)]
    rw [m.compare_live s tc hf rad hi hj aeq,m.compare_live s tc hf rad hj hi (Ne.symm aeq)]
  have every (i j : Q) : diff K (run δ (a++f) i) (run δ (a++f) j) =
      diff K (run δ (b++f) i) (run δ (b++f) j) := by
    have h := s E eq stable ⟨_,_,ne,pair⟩ i j []
    simpa only [p,q,run_nil,action_diff] using h
  exact compare_all _ _ (fun i j h ↦ determined h (every i j))
    (fun i j h ↦ determined h (every i j).symm)

/-- Full upper bound in terms of the actual Jacobson radical of the generated
    algebra over a characteristic zero field. No rank-two hypothesis is used. -/
theorem radical_depth (m : Minimum δ r) (s : Simple δ)
    (l : List (List A × List A)) (h : ∀ p ∈ l, ModRad δ K p.1 p.2)
    (nz : chain δ K l ≠ 0) :
    1+(2^(l.length+1)-1)*(r-1) ≤ Fintype.card Q :=
  depth m s l (fun p hp ↦ m.radical_test s (h p hp)) nz

#print axioms Minimum.radical_test
#print axioms radical_depth
end Layers

end Cerny104
