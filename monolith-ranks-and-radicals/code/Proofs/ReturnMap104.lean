/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MinimumTests104

/-!
# A real word undoing every nonconstant return on a minimum image
-/

@[expose] public section

noncomputable section

namespace Cerny104

namespace Layers
open Finset Design

variable {Q A : Type*} [DecidableEq Q] [Fintype Q] {δ : A → Q → Q}
  {r : ℕ} {a b v f t : List A}

def rpt (w : List A) (n : ℕ) := (List.replicate n w).flatten

lemma rpt_add (w : List A) (i j : ℕ) : rpt w (i+j) = rpt w i ++ rpt w j := by
  simp only [rpt,List.replicate_add,List.flatten_append]

lemma rpt_succ (w : List A) (i : ℕ) : rpt w (i+1) = w ++ rpt w i := by
  simp [rpt,List.replicate_succ]

theorem repeat_on {E : Finset Q} (h : E.image (run δ v) = E) :
    ∃ j : ℕ, ∀ x ∈ E, run δ (v ++ rpt v j) x = x := by
  have stable (i : ℕ) : E.image (run δ (rpt v i)) = E := by
    induction i with
    | zero =>
      change E.image id = E
      exact image_id
    | succ i ih => rw [rpt_succ,run_cat,← image_image,h,ih]
  obtain ⟨i,j,ne,eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ run δ (rpt v k))
  have per : ∃ i j : ℕ, run δ (rpt v i) = run δ (rpt v (i+(j+1))) := by
    rcases lt_or_gt_of_ne ne with hlt|hlt
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt hlt
      exact ⟨i,d,eq⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact ⟨j,d,eq.symm⟩
  obtain ⟨i,j,hp⟩ := per
  rw [rpt_add,rpt_succ,run_cat] at hp
  refine ⟨j,?_⟩
  intro y hy
  rw [← stable i] at hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  exact (congrFun hp x).symm

theorem Minimum.bridge (m : Minimum δ r) (s : Simple δ) (ht : rk δ t = r)
    (hf : rk δ f = r) :
    ∃ u : List A, u = (u.take (u.length-t.length)) ++ t ∧
       (colours (run δ f)).image (run δ u) = colours (run δ t) := by
  obtain ⟨x,y,nxy⟩ := two.mp (m.lower.trans_eq hf.symm)
  obtain ⟨w,hw⟩ := distinguish s (m.lower.trans_eq ht.symm) nxy
  refine ⟨w++t,?_,?_⟩
  · simp
  rw [← colours_cat]
  have g : rk δ (f++(w++t)) = r := by
    rw [← List.append_assoc]
    apply m.rank_suffix ht
    rw [List.append_assoc]
    apply two.mpr
    rw [run_cat]
    exact ⟨x,y,hw⟩
  apply eq_of_subset_of_card_le _ (ht.le.trans g.ge)
  rw [← List.append_assoc,run_cat]
  exact colours_sub _ _

theorem Minimum.fills (m : Minimum δ r)
    (hf : rk δ f = r) (hi : 1 < rk δ (t++(a++f))) :
    (colours (run δ t)).image (run δ (a++f)) = colours (run δ f) := by
  rw [← colours_cat,← List.append_assoc]
  apply eq_of_subset_of_card_le
  · rw [run_cat]; exact colours_sub _ _
  rw [← List.append_assoc] at hi
  exact hf.le.trans (m.minimal _ hi)

/-- If a test after a word is nonconstant on a minimum image E, it has
    a word inverse there that takes every state into E. -/
theorem Minimum.return_map (m : Minimum δ r) (s : Simple δ) (ht : rk δ t = r)
    (hf : rk δ f = r) (hi : 1 < rk δ (t++(a++f))) :
    ∃ w, (∀ x, run δ w x ∈ colours (run δ t)) ∧
      (∀ x ∈ colours (run δ t), run δ ((a++f)++w) x = x) ∧
      Set.InjOn (run δ w) ↑(colours (run δ f)) := by
  obtain ⟨u,hu,hit⟩ := m.bridge s ht hf
  let E := colours (run δ t)
  let v := (a++f)++u
  have fill := m.fills hf hi
  have cycle : E.image (run δ v) = E := by
    dsimp [E,v]
    rw [run_cat δ (a++f),← image_image,fill,hit]
  obtain ⟨j,hj⟩ := repeat_on cycle
  let w := u++rpt v j
  have fix : ∀ x ∈ E, run δ ((a++f)++w) x = x := by
    intro x hx
    dsimp [w]
    rw [← List.append_assoc]
    exact hj x hx
  refine ⟨w,?_,fix,?_⟩
  · intro x
    have step : run δ u x ∈ E := by
      rw [hu,run_cat]
      exact mem_colours.mpr ⟨_,rfl⟩
    have closed (i : ℕ) (y : Q) (hy : y ∈ E) : run δ (rpt v i) y ∈ E := by
      induction i generalizing y with
      | zero => exact hy
      | succ i ih =>
        rw [rpt_succ,run_cat]
        apply ih
        exact cycle ▸ mem_image_of_mem (run δ v) hy
    rw [show w = u++rpt v j from rfl,run_cat]
    exact closed j _ step
  · intro x hx y hy hxy
    change x ∈ colours (run δ f) at hx
    change y ∈ colours (run δ f) at hy
    rw [← fill] at hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have fi := fix i hi
    have fj := fix j hj
    rw [run_cat] at fi fj
    have e : i = j := fi.symm.trans (hxy.trans fj)
    rw [e]

end Layers

end Cerny104
