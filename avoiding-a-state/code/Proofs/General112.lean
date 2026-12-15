/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Contest112
public import Entry112

/-!
# A bound for avoiding some member of a set in an arbitrary finite action
-/

@[expose] public section

noncomputable section

namespace Cerny112

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

theorem log_estimate : Real.log 2 ≤ 3/4 := by
  have c := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ) ≤ (23/20:ℝ)^5)
  rw [Real.log_pow] at c
  norm_num at c
  linarith only [c, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<23/20)]

theorem pay_entry (fee : 2*l ≤ m*(m+1)) (eq : n = r+m) :
    (l:ℝ) + budget r ≤ budget n := by
  subst n
  have f : 2*(l:ℝ) ≤ (m:ℝ)*(m+1) := by exact_mod_cast fee
  unfold budget
  push_cast
  linarith only [f,show 0 ≤ (m:ℝ) by positivity,show 0 ≤ (m:ℝ)*r by positivity,
    show 0 ≤ ((m:ℝ)+2*r)*m*(3/4 - Real.log 2) from
      mul_nonneg (by positivity) (sub_nonneg.mpr log_estimate)]

def subaction (cl : Closed δ S) : A → ↥S → ↥S :=
  fun a y ↦ ⟨δ a y.val,cl a (mem_image_of_mem _ y.property)⟩

omit [Fintype Q] in
theorem subaction_run (cl : Closed δ S) (w : List A) (x : ↥S) :
    (run (subaction cl) w x).val = run δ w x.val := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (subaction cl a x)

theorem in_reach (possible : CanMiss δ P) (reach : S = forward δ P) :
    ∃ w : List A, (w.length:ℝ) ≤ budget (S.card-P.card+1) ∧ ¬ P ⊆ go δ S w := by
  classical
  subst S
  let S := forward δ P
  have cl : Closed δ S := closed_forward δ P
  have sb : P ⊆ S := sub_forward δ P
  let H : Finset (↥S) := univ.filter fun x ↦ x.val ∈ P
  have mem (x : ↥S) : x ∈ H ↔ x.val ∈ P := by simp [H]
  have im : H.image Subtype.val = P := by
    ext x
    constructor
    · intro h
      obtain ⟨x,mx,rfl⟩ := mem_image.mp h
      exact (mem x).mp mx
    · intro h
      exact mem_image.mpr ⟨⟨x,sb h⟩,(mem _).mpr h,rfl⟩
  have card : H.card = P.card := by
    rw [← im,card_image_of_injective _ Subtype.val_injective]
  have sc : Root (subaction cl) H := by
    intro y
    obtain ⟨w,mw⟩ := mem_forward.mp y.property
    obtain ⟨x,mx,e⟩ := mem_go.mp mw
    exact ⟨w,mem_go.mpr ⟨⟨x,sb mx⟩,(mem _).mpr mx,
      Subtype.ext ((subaction_run cl w _).trans e)⟩⟩
  have transfer (w : List A) : H ⊆ out (subaction cl) w ↔ P ⊆ go δ S w := by
    constructor
    · intro sub x hx
      obtain ⟨y,_,e⟩ := mem_go.mp (sub ((mem ⟨x,sb hx⟩).mpr hx))
      exact mem_go.mpr ⟨_,y.property,(subaction_run cl w y).symm.trans
        (congrArg Subtype.val e)⟩
    · intro sub x hx
      obtain ⟨y,my,e⟩ := mem_go.mp (sub ((mem x).mp hx))
      exact mem_go.mpr ⟨⟨y,my⟩,mem_univ _,Subtype.ext ((subaction_run cl w _).trans e)⟩
  obtain ⟨v,no⟩ := possible
  have can : CanMiss (subaction cl) H :=
    ⟨v,fun sub ↦ no (((transfer v).mp sub).trans (go_sub ..))⟩
  obtain ⟨w,d,b⟩ := root_bound sc can
  rw [size,Fintype.card_coe,card] at d
  exact ⟨w,d,fun sub ↦ b ((transfer w).mpr sub)⟩

/-- The bound is uniform in the alphabet and needs neither strong
connectivity nor synchronizability. Missing at least one member suffices. -/
theorem general_bound (possible : CanMiss δ P) : Within δ P (budget (size P)) := by
  let S := forward δ P
  obtain ⟨u,d,h⟩ := isolate (closed_forward δ P) rfl
  obtain ⟨w,dw,no⟩ := in_reach possible (S:=S) rfl
  have p := card_le_card (show P ⊆ S from sub_forward δ P)
  have l := card_le_univ S
  have b := pay_entry (r:=S.card-P.card+1) (n:=size P) d (by unfold size;dsimp [S] at *;omega)
  refine ⟨u++w,?_,?_⟩
  · rw [List.length_append,Nat.cast_add]
    exact (add_le_add_right dw _).trans b
  · rw [out_append]
    intro sub
    apply no
    intro x hx
    obtain ⟨y,my,e⟩ := mem_go.mp (sub hx)
    rcases h y my with ys|ny
    · exact mem_go.mpr ⟨_,ys,e⟩
    exact False.elim (ny w (e.symm ▸ sub_forward δ P hx))

theorem avoid_point (possible : ∃ w, p ∉ out δ w) :
    ∃ w : List A, (w.length:ℝ) ≤ 2*(Fintype.card Q:ℝ)*Fintype.card Q*(1-Real.log 2) +
      Fintype.card Q + 2 ∧ p ∉ out δ w := by
  have can : CanMiss δ {p} := by simpa only [CanMiss,singleton_subset_iff] using possible
  have eq : size ({p} : Finset Q) = Fintype.card Q := by
    have := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨p⟩)
    unfold size
    rw [card_singleton]
    omega
  simpa only [Within,eq,budget,singleton_subset_iff] using general_bound can

#print axioms general_bound
#print axioms avoid_point

end Cerny112
