/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Collision111

/-!
# Cheap stars have singleton preimages at every hard starting point
-/

@[expose] public section

noncomputable section

namespace Cerny111

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}


open Cerny110

variable {P S T : Finset Q} {p : Q} {β : A → Q → Q}

variable [Fintype Q]

/-- A set that meets the image of every word up to time t. -/
def Hit (δ : A → Q → Q) (S : Finset Q) (t : ℕ) : Prop :=
  ∀ w : List A, w.length ≤ t → ∃ x, run δ w x ∈ S

def core (δ : A → Q → Q) (t : ℕ) : Finset Q := by
  classical
  exact univ.filter (fun x ↦ ∀ w : List A, w.length ≤ t → x ∈ out δ w)

theorem mem_core : p ∈ core δ t ↔ ∀ w : List A, w.length ≤ t → p ∈ out δ w := by
  classical
  simp [core]

theorem core_mandatory (δ : A → Q → Q) (t : ℕ) : Mandatory δ (core δ t) t :=
  fun w hw _ m ↦ mem_core.mp m w hw

/-- One word works simultaneously for every cheap neighbor, with a separate
collision test allowed for each possible neighbor. -/
theorem star_word (sc : TransitiveAction δ)
    (safe : Safe δ {p} (Fintype.card Q - 1 + h)) (x : Q) :
    ∃ w : List A, w.length ≤ Fintype.card Q - 1 ∧ run δ w p = x ∧
      ∀ y, run δ w y ∈ near δ univ h x ↔ y = p := by
  obtain ⟨w,d,e⟩ := sc.short p x
  refine ⟨w,d,e,fun y ↦ ⟨fun m ↦ ?_,?_⟩⟩
  · obtain ⟨v,dv,f⟩ := (mem_near.mp m).2
    have j : run δ (w ++ v) p = run δ (w ++ v) y := by
      simp only [run_cat,Function.comp_apply,e,f]
    exact (safe _ (by rw [List.length_append]; omega) (mem_singleton_self _) j).symm
  rintro rfl
  rw [e]
  exact self_near (mem_univ _) _ _

theorem transfer (sc : TransitiveAction δ)
    (safe : Safe δ {p} (Fintype.card Q - 1 + h)) :
    Safe δ (core δ (Fintype.card Q - 1)) h := by
  intro u d x mx y e
  obtain ⟨w,dw,ey,k⟩ := star_word sc safe y
  obtain ⟨q,_,eq⟩ := mem_go.mp (mem_core.mp mx w dw)
  have b := (k q).mp (by
    rw [eq]
    exact mem_near.mpr ⟨mem_univ _,⟨u,d,e.symm⟩⟩)
  rw [b,ey] at eq
  exact eq.symm

theorem star_hit (sc : TransitiveAction δ)
    (safe : Safe δ {p} (Fintype.card Q - 1 + h))
    (sub : S ⊆ near δ univ h x) (hit : Hit δ S (t + (Fintype.card Q - 1))) :
    p ∈ core δ t := by
  obtain ⟨w,d,_,k⟩ := star_word sc safe x
  apply mem_core.mpr
  intro v dv
  obtain ⟨y,e⟩ := hit (v ++ w) (by rw [List.length_append]; omega)
  rw [run_cat,Function.comp_apply] at e
  exact mem_go.mpr ⟨y,mem_univ _,(k _).mp (sub e)⟩

/-- Simultaneous avoidance, for free choice of a center. -/
theorem clear_star (sc : TransitiveAction δ)
    (safe : Safe δ {p} (Fintype.card Q - 1 + h)) (gone : p ∉ out δ v) (x : Q) :
    ∃ w : List A, w.length ≤ Fintype.card Q - 1 ∧ run δ w p = x ∧
      Disjoint (out δ (v ++ w)) (near δ univ h x) := by
  obtain ⟨w,d,e,k⟩ := star_word sc safe x
  refine ⟨w,d,e,disjoint_left.mpr ?_⟩
  intro y my mo
  rw [out_append] at my
  obtain ⟨u,mu,rfl⟩ := mem_go.mp my
  exact gone ((k u).mp mo ▸ mu)

theorem protected_core (sc : TransitiveAction δ)
    (safe : Safe δ {p} (Fintype.card Q))
    (nontrivial : 0 < Fintype.card Q) :
    ∃ W : Wiring δ (core δ (Fintype.card Q - 1)),
      Closed W.machine (other (core δ (Fintype.card Q - 1))) := by
  have b := transfer (h:=1) sc (safe.lower (by omega))
  exact ⟨(b.clean le_rfl).wire,Wiring.closed _⟩

end Cerny111
