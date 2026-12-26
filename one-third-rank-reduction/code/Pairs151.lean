/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Sizes151

/-!
# The price of a merger confined to a single quotient class at each step
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q I : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
    {δ : A → Q → Q} {τ : A → I → I} {π : Q → I} {x y : Q}
    {u v w : List A} {a : A} {n m k h d H L B J K D T G N U V M j s t r : ℕ}


def pool (π : Q → I) : Finset (Q × Q) :=
  univ.biUnion fun x ↦ (cell π (π x)).image (fun y ↦ (x,y))

omit [Fintype I] in
theorem pool_bound (small : ∀ i, (cell π i).card ≤ m) :
    (pool π).card ≤ Fintype.card Q*m := by
  refine card_biUnion_le.trans ?_
  have l (x : Q) (_ : x ∈ univ) :
      ((cell π (π x)).image (fun y ↦ (x,y))).card ≤ m :=
    card_image_le.trans (small _)
  simpa using sum_le_sum l

def bothAction (δ : A → Q → Q) (a : A) (p : Q × Q) := (δ a p.1,δ a p.2)

omit [Fintype Q] [DecidableEq Q] in
theorem run_both (δ : A → Q → Q) (w : List A) (x y : Q) :
    run (bothAction δ) w (x,y) = (run δ w x,run δ w y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih => exact ih (δ a x) (δ a y)

omit [Fintype I] in
theorem Factor.pair (p : Factor δ τ π) (same : π x = π y)
    (e : run δ v x = run δ v y) : MeetBy δ (pool π).card x y := by
  let R := ball (bothAction δ) {(x,y)} (pool π).card
  have sub : R ⊆ pool π := by
    intro z h
    obtain ⟨w,_,rfl⟩ := ball_point.mp h
    rw [run_both]
    apply mem_biUnion.mpr
    refine ⟨_,mem_univ (run δ w x),mem_image.mpr ⟨run δ w y,?_,rfl⟩⟩
    rw [in_cell,p.word,p.word,same]
  have bound := card_le_card sub
  have reach : (run δ v y,run δ v y) ∈ R := by
    apply ball_stop (Subset.refl R) (by rw [card_singleton]; omega)
    exact mem_forward.mpr ⟨v,mem_go.mpr ⟨_,mem_singleton_self _,by rw [run_both,e]⟩⟩
  obtain ⟨w,c,l⟩ := ball_point.mp reach
  rw [run_both,Prod.mk.injEq] at l
  exact ⟨w,c,l.1.trans l.2.symm⟩

def Bottom (τ : A → I → I) (w : List A) :=
  ∀ v, (out τ w).card ≤ (out τ v).card

theorem bottom_exists (τ : A → I → I) : ∃ w, Bottom τ w := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ w, (out τ w).card = n
  have ok : ∃ n, P n := ⟨_,[],rfl⟩
  obtain ⟨w,h⟩ := Nat.find_spec ok
  exact ⟨w,fun v ↦ h.le.trans (Nat.find_min' ok ⟨v,rfl⟩)⟩

theorem Bottom.after (h : Bottom τ w) (u : List A) : Bottom τ (w++u) := by
  intro v
  rw [out_append]
  exact (go_le ..).trans (h v)

theorem Factor.drop (p : Factor δ τ π) (low : Bottom τ w)
    (more : (out δ v).card < (out δ w).card) :
    ∃ u : List A, u.length ≤ (pool π).card ∧ (out δ (w++u)).card < (out δ w).card := by
  have dec : (go δ (out δ w) v).card < (out δ w).card :=
    (card_le_card (go_sub δ _ v)).trans_lt more
  obtain ⟨x,hx,y,hy,d,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to dec
    (f:=run δ v) (fun _ h ↦ run_mem h ..)
  have cap := low (w++v)
  rw [out_append] at cap
  have entry (z : Q) (hz : z ∈ out δ w) : π z ∈ out τ w := by
    rw [← p.out_image]
    exact mem_image_of_mem _ hz
  have l : π x = π y := go_inj cap (entry x hx) (entry y hy)
    (by rw [← p.word,← p.word,e])
  obtain ⟨u,t,m⟩ := p.pair l e
  exact ⟨u,t,by rw [out_append]; exact lt_of_not_ge fun f ↦ d (go_inj f hx hy m)⟩

#print axioms Factor.drop

end Cerny151
