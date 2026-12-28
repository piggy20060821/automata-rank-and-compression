/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Offsets152
public import Separate152

/-!
# Marking few states confines the differences between dependent times
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Function

open scoped Classical
universe uQ
variable {Q : Type uQ} {p : Q → Q} {x y : Q} {I : Finset (Finset Q)}
    {C R X Y Z P : Finset Q} {D U V : Finset ℕ} {m t s j i k n l L h W K : ℕ}

variable {H : Finset Q → Prop} {b : List ℕ} {A : Type*}
    {δ : A → Q → Q} {a : A} {d : ℕ}

def diffs (U : Finset ℕ) := (U ×ˢ U).image (fun z ↦ (z.1:ℤ)-z.2)

def gaps [DecidableEq Q] (p : Q → Q) (R : Finset Q) (I : Finset (Finset Q)) (b : List ℕ)
    (X : Finset Q) (n m : ℕ) :=
  X.biUnion (fun y ↦ diffs (offsets p R I b y n m))

variable [DecidableEq Q]

theorem gaps_size (s : ∀ t < 2*n, (R.filter (Occurs I (rows p b) t)).card ≤ W)
    (many : n ≤ m*L) (pos : 0 < n) (dX : X.card ≤ d) :
    (gaps p R I b X n m).card ≤ d*(2*W*L)^2 := by
  refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ dX)
  intro y _
  refine card_image_le.trans ?_
  rw [card_product,← sq]
  exact Nat.pow_le_pow_left (offset_size s many pos y) _

def marked (p : Q → Q) (R : Finset Q) (I : Finset (Finset Q))
    (X : Finset Q) (n m L : ℕ) :=
  skip p (live p I R) L ∪ heads p R X n m

theorem marked_size [Fintype Q] (p : Q → Q) (R : Finset Q) (I : Finset (Finset Q))
    (nn : Fintype.card Q ≤ n) (many : n ≤ m*L) (pos : 0 < L) (dX : X.card ≤ d) :
    (marked p R I X n m L).card ≤ (1+d)*m := by
  have u := Nat.le_of_mul_le_mul_right
    ((skip_size p (live p I R) L).trans (nn.trans many)) pos
  rw [Nat.add_mul,one_mul]
  exact (card_union_le ..).trans (Nat.add_le_add u ((heads_size ..).trans
    (Nat.mul_le_mul_right _ dX)))

theorem gap_rule [Fintype Q] (nn : Fintype.card Q ≤ n) (sub : Y ⊆ R)
    (fix : ∀ x ∈ marked (δ a) R I (holes δ a) n m L, Fixed H Y x) :
    Spacing H Y I (rows (δ a) (factors (δ a) I R L)) (range (n+1))
      (gaps (δ a) R I (factors (δ a) I R L) (holes δ a) n m) := by
  intro i u j v x w r s free
  have off : x ∉ marked (δ a) R I (holes δ a) n m L := fun h ↦ free (fix x h)
  have t : x ∉ periodicPts (δ a) := by
    intro h
    obtain ⟨C,c,e⟩ := r
    exact e (cyclic_off c (sub w) h (fun k ↦ off (mem_union_left _ k)) i)
  obtain ⟨y,o,k,l,rfl⟩ := on_path t
  have e := l.trans_le nn
  have g : m ≤ (marks (δ a) R y k).card :=
    many_marks o e (sub w) t (fun k ↦ off (mem_union_right _ k))
  have h₁ := is_offset r e (Nat.le_of_lt_succ (mem_range.mp u)) g
  have h₂ := is_offset s e (Nat.le_of_lt_succ (mem_range.mp v)) g
  exact mem_biUnion.mpr ⟨y,o,mem_image.mpr
    ⟨(k+j,k+i),mem_product.mpr ⟨h₂,h₁⟩,by dsimp;omega⟩⟩

#print axioms gap_rule
#print axioms gaps_size

end Cerny152
