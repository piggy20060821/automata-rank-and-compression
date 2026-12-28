/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import ClosedMasks
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring

/-!
# From bounded coefficient lists to actual integer decoding identities
-/

@[expose] public section

noncomputable section

namespace ThreeRead

open ThreeRead.TreeGate
open scoped Fin.CommRing Classical

abbrev Twice (B : Type*) := B × B

abbrev Lists (B C : Type*) := (B → Bit) × (Twice B → Bit) × (Twice (Twice B) → Bit) ×
  (Twice (Twice (Twice B)) → Bit) × (C → Slot)

def width (p : ℕ) : ℕ := p + p^2 + p^4 + p^8
def cap (p q : ℕ) : ℕ := 144 * 2^width p * 3^q

variable {I B C : Type*} [Fintype B] [Fintype C] (v : B → I → Bit) (w : C → I → Slot)

def listing (c : Lists B C) : Rows v w :=
  let a := eval v c.1
  let b := eval (pair v) c.2.1
  let d := eval (pair (pair v)) c.2.2.1
  let e := eval (pair (pair (pair v))) c.2.2.2.1
  let f := eval w c.2.2.2.2
  ⟨fun i ↦ (pack (a i) (b i) (d i) (e i), f i),
    ⟨⟨c.1, fun _ ↦ (split0 _ _ _ _).symm⟩, ⟨c.2.1, fun _ ↦ (split1 _ _ _ _).symm⟩,
     ⟨c.2.2.1, fun _ ↦ (split2 _ _ _ _).symm⟩,
     ⟨c.2.2.2.1, fun _ ↦ (split3 _ _ _ _).symm⟩, ⟨c.2.2.2.2, fun _ ↦ rfl⟩⟩⟩

theorem onto : Function.Surjective (listing v w) := by
  rintro ⟨f,⟨⟨a,ha⟩,⟨b,hb⟩,⟨d,hd⟩,⟨e,he⟩,⟨l,hl⟩⟩⟩
  refine ⟨(a,b,d,e,l), Subtype.ext (funext fun i ↦ ?_)⟩
  simp only [listing, ha, hb, hd, he, hl, pack_split]

@[instance_reducible] def enumRows : Fintype (Rows v w) := by
  classical
  exact Fintype.ofSurjective _ (onto v w)

theorem list_count :
    Fintype.card (Lists B C) = 2^width (Fintype.card B) * 3^Fintype.card C := by
  classical
  simp only [Lists, Twice, Bit, Slot, width, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    pow_add]
  ring

theorem bound [Fintype (Rows v w)] :
    Fintype.card (State v w × Slot) ≤ cap (Fintype.card B) (Fintype.card C) := by
  classical
  have h := Fintype.card_le_of_surjective _ (onto v w)
  rw [list_count] at h
  simp only [State, Colour, Leaf, Slot, Fintype.card_prod, Fintype.card_fin]
  refine (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left (16 * 3) h)).trans ?_
  unfold cap
  exact le_of_eq (by ring)

structure Design (I : Type*) [DecidableEq I] (n m : ℕ) where
  G : I → Fin n → ℤ
  query : I → Fin m → Slot → Fin n
  binary : ∀ i q, G i q = 0 ∨ G i q = 1
  disjoint : ∀ {j p r t u}, query j p t = query j r u → p = r ∧ t = u
  recover : ∀ i j p, G i (query j p 0) - G i (query j p 1) - G i (query j p 2) =
      if i = j then 1 else 0

def realize {H R : Type*} [Fintype H] [Fintype R] [DecidableEq I] (s : Masks I H R) :
    Design I (Fintype.card (H × Slot)) (Fintype.card (Fin 18 × R)) where
  G i q := s.col i ((Fintype.equivFin _).symm q)
  query j p t := Fintype.equivFin _ (s.query j ((Fintype.equivFin _).symm p) t)
  binary _ _ := s.col_binary _ _
  disjoint {j p r t u} h := by
    obtain ⟨e,d⟩ := s.disjoint ((Fintype.equivFin _).injective h)
    exact ⟨(Fintype.equivFin _).symm.injective e, d⟩
  recover i j p := by
    simp only [Equiv.symm_apply_apply]
    exact s.column_sum i j _

def Available (I : Type*) [DecidableEq I] (L : ℕ) : Prop :=
  ∃ n m, 0 < m ∧ 8 * m = n ∧ n ≤ L ∧ Nonempty (Design I n m)

theorem available [DecidableEq I] (u : Inputs v w) :
    Available I (cap (Fintype.card B) (Fintype.card C)) := by
  let _ := enumRows v w
  let _ : Nonempty (Rows v w) := ⟨listing v w 0⟩
  refine ⟨_,_, Fintype.card_pos, ?_, bound v w, ⟨realize u.masks⟩⟩
  simp only [State, Colour, Leaf, Slot, Fintype.card_prod, Fintype.card_fin]
  omega

end ThreeRead
