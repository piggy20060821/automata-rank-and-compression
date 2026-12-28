/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Products

/-!
# Digitwise form of the controlled inverse permutations
-/

@[expose] public section

namespace ThreeRead

open ThreeRead.TreeGate
open scoped Fin.CommRing

def x0 (x : Leaf) : Bit := ⟨x.val / 8 % 2, Nat.mod_lt _ (by decide)⟩
def x1 (x : Leaf) : Bit := ⟨x.val / 4 % 2, Nat.mod_lt _ (by decide)⟩
def x2 (x : Leaf) : Bit := ⟨x.val / 2 % 2, Nat.mod_lt _ (by decide)⟩
def x3 (x : Leaf) : Bit := ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩

def pack (a b c d : Bit) : Leaf :=
  ⟨(8 * a.val + 4 * b.val + 2 * c.val + d.val) % 16, Nat.mod_lt _ (by decide)⟩

theorem pack_split : ∀ x, pack (x0 x) (x1 x) (x2 x) (x3 x) = x := by decide

theorem split0 : ∀ a b c d, x0 (pack a b c d) = a := by decide
theorem split1 : ∀ a b c d, x1 (pack a b c d) = b := by decide
theorem split2 : ∀ a b c d, x2 (pack a b c d) = c := by decide
theorem split3 : ∀ a b c d, x3 (pack a b c d) = d := by decide

def mix (x y : Leaf) : Leaf :=
  pack (x0 x + x0 y) (x1 x + x1 y) (x2 x + x2 y) (x3 x + x3 y)

theorem mix_invol : ∀ x y, mix x (mix x y) = y := by decide

theorem mix_comm : ∀ x y, mix x y = mix y x := by decide

def bitval (a : Bool) : Bit := if a then 1 else 0
def tritval (b : Bool) : Slot := if b then 1 else 0

def actLeaf (t : Slot) (a : Bool) (x : Leaf) : Leaf := if a then rev t x else x
def actSlot (t : Slot) (b : Bool) (y : Slot) : Slot := if b then y + t else y

def p0 (t : Slot) : Bit := x0 (rev t 0)
def p1 (t : Slot) (a : Bit) : Bit := x1 (rev t (pack a 0 0 0))
def p2 (t : Slot) (a b : Bit) : Bit := x2 (rev t (pack a b 0 0))
def p3 (t : Slot) (a b c : Bit) : Bit := x3 (rev t (pack a b c 0))

theorem step0 : ∀ x t a, x0 (actLeaf t a x) = x0 x + bitval a * p0 t := by decide

theorem step1 : ∀ x t a, x1 (actLeaf t a x) = x1 x + bitval a * p1 t (x0 x) := by
  decide

theorem step2 : ∀ x t a, x2 (actLeaf t a x) = x2 x + bitval a * p2 t (x0 x) (x1 x) := by
  decide

theorem step3 : ∀ x t a, x3 (actLeaf t a x) = x3 x + bitval a * p3 t (x0 x) (x1 x) (x2 x) := by
  decide

theorem stepSlot : ∀ y t b, actSlot t b y = y + tritval b * t := by decide

end ThreeRead
