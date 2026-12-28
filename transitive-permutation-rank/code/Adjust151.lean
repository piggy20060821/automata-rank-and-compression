/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Folds151

/-!
# Correcting a column at all but a single input
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


def Lifts (δ : A → Q → Q) (S : Finset Q) (w : List A) : Prop :=
  ∀ ⦃f : Q → ℝ⦄, f ∘ run δ w ∈ zone δ S →
    ∃ g ∈ zone δ S, ∀ x ∈ out δ w, g x = f x

def Patch (δ : A → Q → Q) (S : Finset Q) (w : List A) : Prop :=
  ∀ ⦃g : Q → ℝ⦄, g ∈ zone δ S → ∀ (f : Q → ℝ) (p : Q),
    (∀ x, x ≠ p → g x = f (run δ w x)) →
    ∃ h : Q → ℝ, h ∘ run δ w = g ∧ ∀ y, y ≠ run δ w p → h y = f y

def Paired (δ : A → Q → Q) (S : Finset Q) (w : List A) : Prop :=
  ∀ ⦃u a⦄, w = u++[a] → ∀ ⦃x p y q⦄, Folds δ S a x p y q →
    x ∈ out δ u → y ∈ out δ u → p ∈ out δ u

theorem Window.key (b : Window δ S N T) (m : f ∘ δ a ∈ zone δ S) :
    ∃ g ∈ zone δ S, ∀ x ∈ out δ [a], g x = f x := by
  have e : ∃ g ∈ zone δ S, g ∘ δ a = f ∘ δ a := by
    by_cases i : Function.Injective (δ a)
    · have ai : Function.Injective (pullKey δ S a) := by
        intro g h eq
        apply Subtype.ext
        funext z
        obtain ⟨x,rfl⟩ := ((Fintype.bijective_iff_injective_and_card (δ a)).mpr ⟨i,rfl⟩).2 z
        exact congrFun (congrArg Subtype.val eq) x
      obtain ⟨g,h⟩ := LinearMap.surjective_of_injective ai ⟨_,m⟩
      exact ⟨g.val,g.property,congrArg Subtype.val h⟩
    unfold Function.Injective at i
    push Not at i
    obtain ⟨x,y,l,r⟩ := i
    exact b.lift r l _ m (congrArg f l)
  obtain ⟨g,h,w⟩ := e
  refine ⟨g,h,?_⟩
  intro x l
  obtain ⟨t,rfl⟩ := in_range.mp l
  exact congrFun w t

theorem Window.hole_vector (b : Window δ S N T) (l : p ∉ out δ [a]) :
    ∃ q, p ≠ q ∧ q ∉ out δ [a] ∧ ∃ f ∈ zone δ S, Away δ a f ∧ f p ≠ 0 := by
  have ni : ¬Function.Injective (δ a) := by
    intro i
    exact l (in_range.mpr (((Fintype.bijective_iff_injective_and_card (δ a)).mpr ⟨i,rfl⟩).2 p))
  unfold Function.Injective at ni
  push Not at ni
  obtain ⟨x,y,e,r⟩ := ni
  obtain ⟨f,m,h,d⟩ := b.nonzero r e
  have t := fun c ↦ d (b.det l m h c)
  obtain ⟨q,j,k⟩ := b.partner m h p t
  exact ⟨q,j,fun s ↦ k (h q s),f,m,h,t⟩

theorem Window.correct (b : Window δ S N T) (m : f ∘ δ a ∈ zone δ S) :
    f ∈ zone δ S ∨ ∃ q, q ∉ out δ [a] ∧
      ∃ g ∈ zone δ S, ∀ x, x ≠ q → g x = f x := by
  obtain ⟨g,h,e⟩ := b.key m
  by_cases missed : ∃ p, p ∉ out δ [a]
  · obtain ⟨p,l⟩ := missed
    obtain ⟨q,d,t,v,mem,k,u⟩ := b.hole_vector l
    let c := (f p - g p) / v p
    refine Or.inr ⟨q,t,g+c • v,(zone δ S).add_mem h ((zone δ S).smul_mem _ mem),?_⟩
    intro z r
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    by_cases j : z ∈ out δ [a]
    · rw [k _ j,e _ j,mul_zero,add_zero]
    rw [(b.loss.holes l t d j).resolve_right r]
    unfold c
    rw [div_mul_cancel₀ _ u]
    ring
  push Not at missed
  have u : g = f := funext fun x ↦ e _ (missed x)
  exact Or.inl (u ▸ h)

theorem Lifts.prepend (b : Window δ S N T) (l : Lifts δ S w) (p : Patch δ S w)
    (a : A) : Lifts δ S (a::w) := by
  intro f c
  obtain ⟨F,m,r⟩ : ∃ F : Q → ℝ, F ∘ run δ w ∈ zone δ S ∧
      ∀ i ∈ out δ [a], F (run δ w i) = f (run δ w i) := by
    rcases b.correct (a:=a) (f:=f ∘ run δ w) c with e|⟨q,u,h,k,s⟩
    · exact ⟨f,e,fun _ _ ↦ rfl⟩
    obtain ⟨F,e,_⟩ := p k f q s
    exact ⟨F,e.symm ▸ k,fun i mi ↦ (congrFun e i).trans (s i (fun z ↦ u (z ▸ mi)))⟩
  obtain ⟨k,e,t⟩ := l m
  refine ⟨k,e,?_⟩
  intro z s
  obtain ⟨x,rfl⟩ := in_range.mp s
  rw [run_cons,t _ (in_range.mpr ⟨_,rfl⟩)]
  exact r _ (in_range.mpr ⟨x,rfl⟩)

#print axioms Window.correct
#print axioms Lifts.prepend

end Cerny151
