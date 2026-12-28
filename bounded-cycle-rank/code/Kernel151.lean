/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Window151

/-!
# The two omissions give a one-dimensional kernel on the space of tests
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


def pullKey (δ : A → Q → Q) (S : Finset Q) (a : A) : zone δ S →ₗ[ℝ] zone δ S :=
  (LinearMap.funLeft ℝ ℝ (δ a)).restrict fun _ h ↦ zone_shift h a

def Away (δ : A → Q → Q) (a : A) (f : Q → ℝ) : Prop := ∀ y ∈ out δ [a], f y = 0

theorem Away.on_key (e : Away δ a f) (x : Q) : f (δ a x) = 0 :=
  e _ (in_range.mpr ⟨x,rfl⟩)

theorem pullKey_zero {f : zone δ S} : pullKey δ S a f = 0 ↔ Away δ a f.val := by
  constructor
  · intro e y m
    obtain ⟨x,rfl⟩ := in_range.mp m
    exact congrFun (congrArg Subtype.val e) x
  · intro h
    exact Subtype.ext (funext h.on_key)

theorem Window.nonzero (b : Window δ S N T) (ne : x ≠ y) (fold : δ a x = δ a y) :
    ∃ f ∈ zone δ S, Away δ a f ∧ f ≠ 0 := by
  by_contra! no
  have i : Function.Injective (pullKey δ S a) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f e
    exact Subtype.ext (no _ f.property (pullKey_zero.mp e))
  apply ne
  apply b.sep.ext
  intro f h
  obtain ⟨g,r⟩ := LinearMap.surjective_of_injective i ⟨f,h⟩
  have s (t : Q) : g.val (δ a t) = f t := congrFun (congrArg Subtype.val r) t
  rw [← s,← s y,fold]

theorem Window.partner (b : Window δ S N T) (h : f ∈ zone δ S)
    (e : Away δ a f) (p : Q) (m : f p ≠ 0) : ∃ q, p ≠ q ∧ f q ≠ 0 := by
  obtain ⟨q,y,z,k⟩ := b.omit (show p ∉ out δ [a] from fun l ↦ m (e p l))
  by_contra! no
  have r := k.rect b.deep f h
  rw [no q k.distinct.xp,no y k.distinct.xy,no z k.distinct.xz] at r
  exact m (by simpa using r)

theorem Loss.holes (h : Loss δ 2) (l : p ∉ out δ [a]) (r : q ∉ out δ [a])
    (d : p ≠ q) {x : Q} (m : x ∉ out δ [a]) : x=p ∨ x=q :=
  two_lost (subset_univ _) (by rw [card_univ]; exact h a)
    (mem_univ _) l (mem_univ _) r d (mem_univ _) m

theorem Window.det (b : Window δ S N T) (m : p ∉ out δ [a])
    (h : f ∈ zone δ S) (e : Away δ a f) (z : f p = 0) : f = 0 := by
  funext x
  change f x = 0
  by_contra t
  obtain ⟨y,r,k⟩ := b.partner h e x t
  exact (b.loss.holes (a:=a) (p:=x) (q:=y)
    (fun l ↦ t (e x l)) (fun l ↦ k (e y l)) r m).elim
    (fun u ↦ t (u ▸ z)) (fun u ↦ k (u ▸ z))

theorem Window.holes (b : Window δ S N T) (ne : x ≠ y) (fold : δ a x = δ a y) :
    ∃ p q, p ≠ q ∧ p ∉ out δ [a] ∧ q ∉ out δ [a] := by
  obtain ⟨f,h,e,r⟩ := b.nonzero ne fold
  obtain ⟨p,m⟩ : ∃ p, f p ≠ 0 := by
    by_contra! no
    exact r (funext no)
  obtain ⟨q,d,t⟩ := b.partner h e p m
  exact ⟨p,q,d,fun l ↦ m (e p l),fun l ↦ t (e q l)⟩

#print axioms Window.det

end Cerny151
