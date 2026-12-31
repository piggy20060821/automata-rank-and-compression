/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Interpolation153

/-!
# Transferring the last letter of a prefix to the observation
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}
    {Exc : (Q → Q) → Finset Q} {A₀ : Finset ℕ}


def along (δ : A → Q → Q) (w : List A) (i : ℕ) := run δ (w.take i)

theorem Old.longer (o : Old δ S R g h X) (c : h ≤ k) : Old δ S R g k X := by
  obtain ⟨C,⟨v,b,rfl⟩,rfl⟩ := o
  exact ⟨_,⟨v,b.trans c,rfl⟩,rfl⟩

theorem Old.left (u : Old δ S R (along δ w (i+1)) h X)
    (iw : i < w.length) : Old δ S R (along δ w i) (h+1) X := by
  obtain ⟨C,⟨v,b,rfl⟩,rfl⟩ := u
  refine ⟨_,⟨w[i] :: v,by simpa using b,rfl⟩,?_⟩
  ext x
  simp only [mem_traceSet,along,List.take_succ_eq_append_getElem iw,run_cat,
    Function.comp_apply,Cerny149.mem_inv]
  rfl

theorem Old.zero (u : Old δ S R (along δ w 0) h X) (c : h ≤ H) :
    ∃ C, Seen δ S H C ∧ X = R ∩ C := by
  obtain ⟨C,m,rfl⟩ := u.longer c
  refine ⟨C,m,?_⟩
  ext x
  simp [along,run]

theorem SoundAt.all_old (ok : SoundAt δ S R Z g h) (c : Old δ S R g h X) : Ok R Z X := by
  obtain ⟨C,m,rfl⟩ := c
  exact ok m

theorem shorter_position (ok : SoundAt δ S R Z (along δ w i) (h+1))
    (iw : i < w.length) : SoundAt δ S R Z (along δ w (i+1)) h := by
  intro C c
  exact ok.all_old ((show Old δ S R (along δ w (i+1)) h
    (traceSet R (along δ w (i+1)) C) from ⟨C,c,rfl⟩).left iw)

theorem listed_old (f : Flat δ S Dct h) (ok : SoundAt δ S R Z g (h+1))
    (c : Old δ S R g (h+1) X) (m : X.image g ∈ Dct) :
    Old δ S R g h X := by
  obtain ⟨C,b,rfl⟩ := c
  obtain ⟨V,j,t⟩ := f.old b m ((lift_image traceSet_sub).mpr Subset.rfl)
  have a := (lift_image traceSet_sub).mp t
  exact ⟨V,j,(ok b).anti ((ok.lower (Nat.le_succ h)) j) a⟩

def Original (δ : A → Q → Q) (S R : Finset Q) (H : ℕ) (T : Finset Q) :=
  ∃ C, Seen δ S H C ∧ T = R ∩ C

/-- The label occurs in some root trace absent from the fixed initial family. -/
def NewAt (δ : A → Q → Q) (S R : Finset Q) (H : ℕ)
    (w : List A) (i h : ℕ) (x : Q) :=
  ∃ T, Old δ S R (along δ w i) h T ∧ ¬Original δ S R H T ∧ x ∈ T

theorem NewAt.moves (a : NewAt δ S R H w (i+1) h x)
    (iw : i < w.length) (hh : h < k) : NewAt δ S R H w i k x := by
  obtain ⟨T,t,j,l⟩ := a
  exact ⟨T,(t.left iw).longer hh,j,l⟩

#print axioms listed_old
#print axioms NewAt.moves

end Cerny153
