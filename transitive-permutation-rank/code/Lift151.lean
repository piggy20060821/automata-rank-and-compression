/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Kernel151

/-!
# Lifting along one fold and detecting its companion
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


def repair (δ : A → Q → Q) (S : Finset Q) (a : A) (p : Q) (t : zone δ S) :
    zone δ S →ₗ[ℝ] zone δ S :=
  pullKey δ S a + (LinearMap.domRestrict (LinearMap.proj p) (zone δ S)).smulRight t

theorem Window.lift (b : Window δ S N T) (ne : x ≠ y) (fold : δ a x = δ a y)
    (f : Q → ℝ) (m : f ∈ zone δ S) (e : f x = f y) :
    ∃ g ∈ zone δ S, g ∘ δ a = f := by
  obtain ⟨p,_,_,h,_⟩ := b.holes ne fold
  obtain ⟨w,_,s,c⟩ := b.sep ne
  let t : zone δ S := ⟨_,test_mem δ S w⟩
  have tx : t.val x = 1 := ite_eq_left s
  have ty : t.val y = 0 := ite_eq_right c
  have eval (g : zone δ S) (i : Q) :
      (repair δ S a p t g).val i = g.val (δ a i) + g.val p * t.val i := rfl
  have test (g : zone δ S) :
      (repair δ S a p t g).val x = (repair δ S a p t g).val y → g.val p = 0 := by
    rw [eval,eval,tx,ty,fold]
    simp
  have inj : Function.Injective (repair δ S a p t) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro g r
    have n := test g (by rw [r]; rfl)
    apply Subtype.ext
    apply b.det h g.property _ n
    apply pullKey_zero.mp
    apply Subtype.ext
    funext z
    have l := eval g z
    rw [r,n,zero_mul,add_zero] at l
    exact l.symm
  obtain ⟨g,k⟩ := LinearMap.surjective_of_injective inj ⟨f,m⟩
  have h' := test g (by rw [k]; exact e)
  refine ⟨g.val,g.property,?_⟩
  funext z
  have l := eval g z
  rw [k,h',zero_mul,add_zero] at l
  exact l.symm

theorem Window.parallel (b : Window δ S N T) (ne : x ≠ y)
    (fold : δ a x = δ a y) (d : p ≠ q) (other : δ a p = δ a q) :
    Rect δ S x q y p ∨ Rect δ S x p y q := by
  obtain ⟨w,_,s,c⟩ := b.sep ne
  let t := ones (inv δ S w)
  have tx : t x = 1 := ite_eq_left s
  have ty : t y = 0 := ite_eq_right c
  have eq (f : Q → ℝ) (h : f ∈ zone δ S) :
      f p - (f x - f y) * t p = f q - (f x - f y) * t q := by
    have u : f - (f x - f y) • t ∈ zone δ S :=
      (zone δ S).sub_mem h ((zone δ S).smul_mem _ (test_mem δ S w))
    obtain ⟨g,_,r⟩ := b.lift ne fold _ u (by
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,tx,ty];ring)
    have e := congrFun r p
    have j := congrFun r q
    rw [Function.comp_apply,other] at e
    rw [Function.comp_apply] at j
    exact e.symm.trans j
  have diff : t p ≠ t q := by
    intro e
    apply d
    exact b.sep.ext fun f m ↦ by simpa [e] using eq f m
  have cases (z : Q) : t z = 1 ∨ t z = 0 := by
    unfold t ones
    split <;> simp
  rcases cases p with a|a <;> rcases cases q with l|l
  · exact (diff (a.trans l.symm)).elim
  · left; intro f m
    have j := eq f m
    rw [a,l] at j
    linarith
  · right; intro f m
    have j := eq f m
    rw [a,l] at j
    linarith
  exact (diff (a.trans l.symm)).elim

theorem Window.no_triple (b : Window δ S N T) (ne : x ≠ y) (fold : δ a x = δ a y)
    (e : δ a x = δ a z) : z=x ∨ z=y := by
  by_cases k : x = z
  · exact Or.inl k.symm
  right
  rcases b.parallel ne fold k e with l|l
  · exact l.right.cancel b.sep rfl
  exact ((l.same b.sep rfl).2).symm.trans (l.same b.sep rfl).1

#print axioms Window.lift
#print axioms Window.parallel

end Cerny151
