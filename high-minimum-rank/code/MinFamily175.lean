/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Boundary175

/-!
# A family of true minimum images and its one-cell tests
-/

@[expose] public section

noncomputable section

namespace Cerny175

open Finset Module Cerny104 Cerny105 Cerny105.Rows Cerny110
open scoped Classical
universe u
variable {Q : Type u} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P S T U V I J C D : Finset Q} {p q w v z : List A} {x y : Q}
    {i j k b d m n r t : ℕ} {F : Set (Finset Q)} {f g : Q → ℚ}

def Least (δ : A → Q → Q) (z : List A) : Prop :=
  ∀ w : List A, (out δ z).card ≤ (out δ w).card

def family (δ : A → Q → Q) (z : List A) := Set.range (go δ (out δ z))

theorem origin (δ : A → Q → Q) (z : List A) : out δ z ∈ family δ z := ⟨[],go_nil ..⟩

theorem closed (δ : A → Q → Q) (z : List A) : Invariant δ (family δ z) := by
  rintro _ ⟨u,rfl⟩ w
  exact ⟨u++w,go_append ..⟩

theorem Least.size (least : Least δ z) (m : I ∈ family δ z) :
    I.card = (out δ z).card := by
  obtain ⟨u,rfl⟩ := m
  have e := least (z++u)
  rw [out_append] at e
  exact (go_le ..).antisymm e

theorem Least.same (least : Least δ z) (m : I ∈ family δ z) : go δ I z = out δ z :=
  eq_of_subset_of_card_le (go_sub δ _ z) (least.size (closed δ z m z)).ge

theorem Least.once (least : Least δ z) (hy : y ∈ out δ z)
    (cell : ∀ x, x ∈ C ↔ run δ z x = y) : ExactOne (family δ z) C := by
  intro I hi
  have i : Set.InjOn (run δ z) ↑I :=
    go_inj (by rw [least.same hi,least.size hi])
  have hz : y ∈ go δ I z := by rwa [least.same hi]
  obtain ⟨x,hx,e⟩ := mem_go.mp hz
  exact ⟨x,hx,(cell x).mpr e,fun t ht h => i ht hx (((cell t).mp h).trans e.symm)⟩

theorem spread [Nonempty Q] (sc : TransitiveAction δ) (z : List A) (x : Q) :
    ∃ I ∈ family δ z, x ∈ I := by
  obtain ⟨y⟩ := ‹Nonempty Q›
  obtain ⟨u,e⟩ := sc (run δ z y) x
  refine ⟨go δ (out δ z) u,⟨u,rfl⟩,?_⟩
  exact mem_go.mpr ⟨_,run_mem (mem_univ y) δ z,e⟩

theorem difference (sc : TransitiveAction δ)
    (large : (out δ z).card < (out δ p).card) :
    ∃ I ∈ family δ z, ∃ x ∈ go δ I p, x ∉ go δ (out δ z) p := by
  obtain ⟨q,_⟩ := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) large)
  let _ : Nonempty Q := ⟨q⟩
  have ns : ¬ out δ p ⊆ go δ (out δ z) p := fun h =>
    large.not_ge ((card_le_card h).trans (go_le ..))
  obtain ⟨x,hx,nx⟩ := not_subset.mp ns
  obtain ⟨u,_,rfl⟩ := mem_go.mp hx
  obtain ⟨I,i,ui⟩ := spread sc z u
  exact ⟨I,i,_,run_mem ui δ p,nx⟩

theorem escapes (sc : TransitiveAction δ)
    (e : ExactOne (family δ z) C) (h : Reads δ C b f)
    (large : (out δ z).card < (out δ p).card) : Escape δ (family δ z) p f := by
  obtain ⟨I,i,x,hx,nx⟩ := difference sc large
  exact escape h e (closed δ z) (h.accessible sc) (origin δ z)
    i (origin δ z) hx nx

end Cerny175
