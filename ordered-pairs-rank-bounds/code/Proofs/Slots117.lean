/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Palette117

/-!
# Erase every representative colour that can send an earlier endpoint to the wrong side
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d m n D : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}
    {L R : ℕ → Q}

/-- Representative colours available at x after forbidding targets of
bad arcs from all sources having the specified endpoint colour. -/
def slots (Y : Finset Q) (M : Q → Finset Q) (S : Finset Q)
    (g : Q → Fin d) (f : Q → Fin n) (x : Q) :=
  (M x).image f \ ((cell Y g x).biUnion (same M S)).image f

omit [Fintype Q] in section
variable {M : Q → Finset Q} {g : Q → Fin d} {f : Q → Fin n} {b : Fin n}

theorem slot_size (Y : Finset Q) (M : Q → Finset Q) (S : Finset Q)
    (g : Q → Fin d) (f : Q → Fin n) (x : Q) :
    ((M x).image f).card ≤ (slots Y M S g f x).card + wrong Y M S g x := by
  let A := (M x).image f
  let B := ((cell Y g x).biUnion (same M S)).image f
  have c : B.card ≤ wrong Y M S g x := card_image_le.trans card_biUnion_le
  have l : A ∩ B ⊆ B := inter_subset_right
  have := card_sdiff_add_card_inter A B
  exact le_trans this.symm.le (Nat.add_le_add_left ((card_le_card l).trans c) _)

theorem slot_get (m : b ∈ slots Y M S g f x) : ∃ y ∈ M x, f y = b :=
  mem_image.mp (mem_sdiff.mp m).1

theorem signs {u : Q} (m : b ∈ slots Y M S g f x)
    (my : y ∈ Y) (eq : g x = g y) (nei : u ∈ M y) (c : f u = b) :
    u ∉ S ↔ y ∈ S := by
  have odd : ¬(y ∈ S ↔ u ∈ S) := fun q ↦ (mem_sdiff.mp m).2
    (mem_image.mpr ⟨u,mem_biUnion.mpr
      ⟨y,mem_filter.mpr ⟨my,eq⟩,mem_filter.mpr ⟨nei,q⟩⟩,c⟩)
  tauto

def menu (Y : Finset Q) (M : Q → Finset Q) (S : Finset Q)
    (g : Paint Q d) (f : Q → Fin n) (x y : Q) :=
  slots Y M S g.1 f x ×ˢ slots Y M S g.2 f y

theorem menu_size {G : Paint Q d}
    (b : 4*penalties Y M S G x y ≤ k)
    (l : k ≤ 2*((M x).image f).card) (r : k ≤ 2*((M y).image f).card) :
    k*k ≤ 16*(menu Y M S G f x y).card := by
  have m := slot_size Y M S G.1 f x
  have w := slot_size Y M S G.2 f y
  unfold penalties at b
  unfold menu
  rw [card_product]
  have bound := Nat.mul_le_mul
    (show k ≤ 4*(slots Y M S G.1 f x).card by omega)
    (show k ≤ 4*(slots Y M S G.2 f y).card by omega)
  nlinarith only [bound]

end
theorem Slice.options (H : Slice E N K C I Y L R k h)
    (hp : 0<h) (hd : d=256*h) (dk : d≤k) :
    ∃ G : Paint Q d, ∃ f : Q → Fin (16*k), ∃ J ⊆ I, I.card ≤ 4*J.card ∧
      ∀ i ∈ J, Clean E N C I Y L R k G i ∧
        k*k ≤ 16*(menu Y (N i) (C i) G f (L i) (R i)).card := by
  obtain ⟨G,B,u,e,c⟩ := H.first hp hd dk
  have nn (i : ℕ) (mi : i ∈ B) (x : Q) (hx : x ∈ E i) : k ≤ (N i x).card := by
    have a := (H.rangeK i (u mi)).1
    have l := (H.chain.outside i (u mi) x hx).trans
      (Nat.add_le_add_right (card_le_card sdiff_subset) _)
    omega
  obtain ⟨f,J,sub,q,v⟩ := second_choice B (fun i ↦ N i (L i)) (fun i ↦ N i (R i))
    (k:=k) (by omega) (fun i mi ↦ nn _ mi _ (H.left (u mi)))
    (fun i mi ↦ nn _ mi _ (H.right (u mi)))
  exact ⟨G,f,J,sub.trans u,by omega,fun i m ↦
    ⟨c _ (sub m),menu_size (c _ (sub m)).wrong (v i m).1 (v i m).2⟩⟩

end Cerny117
