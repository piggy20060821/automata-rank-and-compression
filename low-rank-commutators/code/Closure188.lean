/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Entry188
public import Operator187

/-!
# Support implications from comparisons in a common right context
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110
open scoped Classical

open Cerny187.Exchange

open Cerny187.Low Cerny180.Thin

namespace Join

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p r z : List A} {y : Q} {m n k H : ℕ} {t a b R : List A} {c d : A} {X Y S : Finset Q}
variable {F B : Finset Q} {E : List A → List A → Prop} {x : Q}

/-- All consequences in the ordered semilattice of subsets with right action.
An edge (a,b) permits replacing the full image of a by that of b. -/
inductive Cover (δ : A → Q → Q) (E : List A → List A → Prop) :
    Finset Q → Finset Q → Prop where
  | sub {X Y : Finset Q} (h : X ⊆ Y) : Cover δ E X Y
  | edge {a b : List A} (h : E a b) : Cover δ E (out δ a) (out δ b)
  | trans {X Y Z : Finset Q} (h : Cover δ E X Y) (g : Cover δ E Y Z) : Cover δ E X Z
  | collect {X Y : Finset Q} (h : ∀ i ∈ X, Cover δ E {i} Y) : Cover δ E X Y
  | post {X Y : Finset Q} (h : Cover δ E X Y) (u : List A) : Cover δ E (go δ X u) (go δ Y u)

/-- F is closed under every implication shifted by an arbitrary right word. -/
def Safe (δ : A → Q → Q) (E : List A → List A → Prop) (F : Finset Q) : Prop :=
  ∀ a b, E a b → ∀ t : List A, go δ (out δ b) t ⊆ F → go δ (out δ a) t ⊆ F

theorem sound (h : Cover δ E X Y) (cl : Safe δ E F) (t : List A) :
    go δ Y t ⊆ F → go δ X t ⊆ F := by
  induction h generalizing t with
  | sub sub => exact fun ok ↦ (go_mono δ sub _).trans ok
  | edge e => exact cl _ _ e t
  | trans _ _ ih jh => exact fun a ↦ ih _ (jh _ a)
  | collect _ ih =>
    intro sub x hx
    obtain ⟨i,m,rfl⟩ := mem_go.mp hx
    exact ih i m _ sub (mem_go.mpr ⟨i,mem_singleton_self _,rfl⟩)
  | post _ u ih => simpa only [go_append] using ih (u++t)

def hull (δ : A → Q → Q) (E : List A → List A → Prop) (Y : Finset Q) : Finset Q :=
  univ.filter fun x ↦ Cover δ E {x} Y

theorem mem_hull : x ∈ hull δ E Y ↔ Cover δ E {x} Y := by simp [hull]

theorem under : X ⊆ hull δ E Y ↔ Cover δ E X Y := by
  constructor
  · exact fun incl ↦ Cover.collect (fun _ h ↦ mem_hull.mp (incl h))
  exact fun h _ hx ↦ mem_hull.mpr ((Cover.sub (singleton_subset_iff.mpr hx)).trans h)

theorem stable (δ : A → Q → Q) (E : List A → List A → Prop) (Y : Finset Q) :
    Safe δ E (hull δ E Y) := by
  intro a b e t sub
  exact under.mpr (((Cover.edge e).post t).trans (under.mp sub))

theorem fixed : Cover δ E X Y ↔ ∀ F, Safe δ E F → Y ⊆ F → X ⊆ F := by
  constructor
  · intro h F cl inc
    have ok := sound h cl []
    simpa using ok (by simpa using inc)
  intro h
  exact under.mp (h _ (stable δ E Y) (under.mpr (.sub (Subset.refl _))))

theorem generated (δ : A → Q → Q) (E : List A → List A → Prop) (X : Finset Q) :
    Safe δ E X ↔ hull δ E X = X := by
  constructor
  · intro cl
    exact Finset.Subset.antisymm
      (fixed.mp (under.mp (Subset.refl (hull δ E X))) X cl (Subset.refl _))
      (under.mpr (.sub (Subset.refl _)))
  intro h
  simpa only [h] using stable δ E X

#print axioms fixed
#print axioms generated

end Join

end Cerny188
