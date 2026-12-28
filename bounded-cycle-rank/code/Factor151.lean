/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Small151
public import All149

/-!
# Selection of a smallest quotient above a prescribed size
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q I : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
    {δ : A → Q → Q} {τ : A → I → I} {π : Q → I} {x y : Q}
    {u v w : List A} {a : A} {n m k h d H L B J K D T G N U V M j s t r : ℕ}


structure Factor (δ : A → Q → Q) (τ : A → I → I) (π : Q → I) : Prop where
  onto : Function.Surjective π
  step : ∀ a x, π (δ a x) = τ a (π x)

omit [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] in
theorem Factor.word (p : Factor δ τ π) (w : List A) (x : Q) :
    π (run δ w x) = run τ w (π x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [run_cons,ih,p.step,run_cons]

omit [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] in
theorem Factor.connected (p : Factor δ τ π) (h : TransitiveAction δ) :
    TransitiveAction τ := by
  intro i j
  obtain ⟨x,rfl⟩ := p.onto i
  obtain ⟨y,rfl⟩ := p.onto j
  obtain ⟨w,e⟩ := h x y
  exact ⟨w,(p.word w _).symm.trans (congrArg π e)⟩

theorem Factor.out_image (p : Factor δ τ π) (w : List A) :
    (out δ w).image π = out τ w := by
  ext i
  constructor
  · intro h
    obtain ⟨y,m,rfl⟩ := mem_image.mp h
    obtain ⟨x,rfl⟩ := in_range.mp m
    exact in_range.mpr ⟨_,(p.word _ _).symm⟩
  intro h
  obtain ⟨i,rfl⟩ := in_range.mp h
  obtain ⟨x,rfl⟩ := p.onto i
  exact mem_image.mpr ⟨_,in_range.mpr ⟨x,rfl⟩,p.word w x⟩

theorem Factor.loss (p : Factor δ τ π) (h : Loss δ d) : Loss τ d := by
  intro a
  have e : univ = out τ [a] ∪ ((out δ [a])ᶜ).image π := by
    rw [← p.out_image,← image_union,union_compl]
    refine Subset.antisymm ?_ (subset_univ _)
    intro i _
    obtain ⟨x,rfl⟩ := p.onto i
    exact mem_image_of_mem _ (mem_univ _)
  rw [← card_univ,e]
  apply (card_union_le ..).trans
  refine Nat.add_le_add le_rfl (card_image_le.trans ?_)
  rw [card_compl]
  have := h a
  omega

omit [DecidableEq Q] in
theorem factor_min (δ : A → Q → Q) (big : k ≤ Fintype.card Q) :
    ∃ I : Type uQ, ∃ _ : Fintype I, ∃ τ : A → I → I, ∃ π : Q → I, Factor δ τ π ∧
      k ≤ Fintype.card I ∧ Cerny147.SmallQuotients τ k := by
  classical
  let P : ℕ → Prop := fun n ↦ k ≤ n ∧
    ∃ I : Type uQ, ∃ _ : Fintype I, ∃ τ : A → I → I, ∃ π : Q → I, Factor δ τ π ∧
      Fintype.card I = n
  have ok : ∃ n, P n :=
    ⟨Fintype.card Q,big,Q,inferInstance,δ,id,⟨fun x ↦ ⟨x,rfl⟩,fun _ _ ↦ rfl⟩,rfl⟩
  obtain ⟨low,I,inst,τ,π,p,eq⟩ := Nat.find_spec ok
  refine ⟨I,inst,τ,π,p,by rwa [eq],?_⟩
  intro R stable proper Y sep
  let : Fintype (Quotient R) := Fintype.ofFinite _
  let f := Quotient.mk R
  have onto : Function.Surjective f := Quotient.mk_surjective
  have lt : Fintype.card (Quotient R) < Fintype.card I := by
    obtain ⟨x,y,l,h⟩ := proper
    exact Fintype.card_lt_of_surjective_not_injective f onto
      (fun j ↦ l (j (Quotient.sound h)))
  have cap : Y.card ≤ Fintype.card (Quotient R) := by
    rw [← card_univ]
    exact card_le_card_of_injOn f (fun _ _ ↦ mem_univ _)
      (fun x a y b e ↦ sep x a y b (Quotient.exact e))
  by_contra! large
  let ρ : A → Quotient R → Quotient R := fun a ↦ Quotient.map (τ a) (fun _ _ ↦ stable a _ _)
  have h : Factor δ ρ (f ∘ π) := ⟨onto.comp p.onto,fun a x ↦ congrArg f (p.step a x)⟩
  have l := Nat.find_min' ok (show P (Fintype.card (Quotient R)) from
    ⟨large.le.trans cap,Quotient R,inferInstance,ρ,f ∘ π,h,rfl⟩)
  omega

#print axioms factor_min

end Cerny151
