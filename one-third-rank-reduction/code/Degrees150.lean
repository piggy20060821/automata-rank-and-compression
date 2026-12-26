/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Columns149

/-!
# Loss of uniformity costs as many new incidences as there are crossed levels
-/

@[expose] public section

noncomputable section

namespace Cerny150

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k j t H L B J K D T G N d s i r M U V : ℕ} {ε b : ℝ}
    {I : Type*} [Fintype I] {p : I → ℝ} {W : I → List A}

/-- Equivalently, the permutation letters alone have a directed path
between every ordered pair. -/
def ST (δ : A → Q → Q) : Prop :=
  ∀ x y, ∃ w : List A, Function.Injective (run δ w) ∧ run δ w x = y

omit [Fintype Q] [DecidableEq Q] in
theorem ST.sc (h : ST δ) : TransitiveAction δ := by
  intro x y
  obtain ⟨w,_,e⟩ := h x y
  exact ⟨w,e⟩

omit [DecidableEq Q] in
theorem levels (st : ST δ) (f g : Q → ℕ) (inc : ∀ x, f x ≤ g x)
    (step : ∀ a, Function.Injective (δ a) → ∀ x, f (δ a x) ≤ g x) (x y : Q) :
    f y - f x ≤ ∑ z, g z - ∑ z, f z := by
  let D := univ.biUnion fun z ↦ Ico (f z) (g z)
  have walk (u : List A) (iu : Function.Injective (run δ u)) (x : Q) :
      Ico (f x) (f (run δ u x)) ⊆ D := by
    induction u generalizing x with
    | nil => simp
    | cons a w ih =>
      change Function.Injective (run δ w ∘ δ a) at iu
      have ia := iu.of_comp
      intro l ml
      rw [run_cons,mem_Ico] at ml
      rcases lt_or_ge l (f (δ a x)) with lt | ge
      · exact mem_biUnion.mpr ⟨x,mem_univ _,mem_Ico.mpr ⟨ml.1,lt.trans_le (step a ia x)⟩⟩
      exact ih (iu.of_comp_right (Finite.surjective_of_injective ia)) (δ a x)
        (mem_Ico.mpr ⟨ge,ml.2⟩)
  obtain ⟨u,iu,rfl⟩ := st x y
  have a := (card_le_card (walk u iu x)).trans card_biUnion_le
  simp only [Nat.card_Ico] at a
  rwa [sum_tsub_distrib _ (fun z _ ↦ inc z)] at a

def orbit (δ : A → Q → Q) (S : Finset Q) (j : ℕ) : Finset (Finset Q) := by
  classical
  exact univ.filter fun P ↦ ∃ w, w.length ≤ j ∧ Function.Injective (run δ w) ∧ inv δ S w = P

theorem mem_orbit : P ∈ orbit δ S j ↔
    ∃ w, w.length ≤ j ∧ Function.Injective (run δ w) ∧ inv δ S w = P := by
  classical
  simp [orbit]

theorem orbit_nonempty (δ : A → Q → Q) (S : Finset Q) (j : ℕ) :
    (orbit δ S j).Nonempty :=
  ⟨S,mem_orbit.mpr ⟨[],Nat.zero_le _,fun _ _ e ↦ e,inv_nil ..⟩⟩

theorem orbit_size (h : P ∈ orbit δ S j) : P.card = S.card := by
  obtain ⟨w,_,iw,rfl⟩ := mem_orbit.mp h
  have eq : (inv δ S w).image (run δ w) = S := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x,m,rfl⟩ := mem_image.mp hy
      exact mem_inv.mp m
    intro m
    obtain ⟨x,rfl⟩ := Finite.surjective_of_injective iw y
    exact mem_image.mpr ⟨x,mem_inv.mpr m,rfl⟩
  exact (card_image_of_injective _ iw).symm.trans (congrArg Finset.card eq)

theorem orbit_bound (δ : A → Q → Q) (S : Finset Q) (j : ℕ) :
    (orbit δ S j).card ≤ Fintype.card Q ^ S.card := by
  have sub : orbit δ S j ⊆ powersetCard S.card univ := fun P h ↦
    mem_powersetCard.mpr ⟨subset_univ P,orbit_size h⟩
  apply (card_le_card sub).trans
  rw [card_powersetCard,card_univ,Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self ..).trans (Nat.descFactorial_le_pow ..)

def degree (δ : A → Q → Q) (S : Finset Q) (j : ℕ) (x : Q) :=
  ((orbit δ S j).filter fun P ↦ x ∈ P).card

theorem degree_sum (δ : A → Q → Q) (S : Finset Q) (j : ℕ) :
    ∑ x, degree δ S j x = (orbit δ S j).card * S.card := by
  have id (x : Q) : degree δ S j x = ∑ P ∈ orbit δ S j, if x ∈ P then 1 else 0 := by
    simp [sum_boole,degree]
  simp_rw [id]
  rw [sum_comm]
  apply sum_const_nat
  intro P hp
  simpa [sum_boole] using orbit_size hp

theorem shift (δ : A → Q → Q) (S : Finset Q) (j : ℕ) (a : A)
    (ia : Function.Injective (δ a)) (x : Q) :
    degree δ S j (δ a x) ≤ degree δ S (j+1) x := by
  apply card_le_card_of_injOn (fun P ↦ inv δ P [a])
  · intro P hp
    obtain ⟨h,m⟩ := mem_filter.mp hp
    obtain ⟨w,l,iw,rfl⟩ := mem_orbit.mp h
    refine mem_filter.mpr ⟨mem_orbit.mpr
      ⟨a::w,by simp; omega,iw.comp ia,?_⟩,mem_inv.mpr m⟩
    exact inv_cat δ S [a] w
  intro P _ R _ e
  change inv δ P [a] = inv δ R [a] at e
  ext y
  obtain ⟨x,rfl⟩ := Finite.surjective_of_injective ia y
  exact (mem_inv (δ:=δ) (u:=[a]) (S:=P) (x:=x)).symm.trans (by rw [e]; exact Cerny149.mem_inv)

theorem degrees (st : ST δ) (S : Finset Q) (j : ℕ) (x y : Q) :
    degree δ S j y - degree δ S j x ≤
      (orbit δ S (j+1)).card*S.card - (orbit δ S j).card*S.card := by
  rw [← degree_sum,← degree_sum]
  refine levels st _ _ (fun z ↦ card_le_card (filter_subset_filter _ ?_)) (shift δ S j) x y
  intro P m
  obtain ⟨w,b,i,e⟩ := mem_orbit.mp m
  exact mem_orbit.mpr ⟨w,b.step,i,e⟩

#print axioms degrees

end Cerny150
