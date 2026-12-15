/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import EightSpace103

/-!
# Extracting a single adjacent difference from one nonzero coordinate
-/

@[expose] public section

noncomputable section

namespace Cerny103

namespace Eight

open Finset

def three (a b c : ℂ) (i : Q) : ℂ :=
  if i = 0 then a else if i = 1 then b else if i = 3 then c else 0

theorem fold_three (v : Row) : push fold v =
    three (v 0 + v 1 + v 3) (v 2 + v 6) (v 4 + v 5 + v 7) := by
  ext i
  exact push_fold v i

theorem swap_first (a b c : ℂ) : push fold (rotate 2 (three a b c)) = three b a c := by
  rw [fold_three]
  change three (0 + 0 + b) (a + 0) (0 + c + 0) = _
  simp

theorem swap_last (a b c : ℂ) : push fold (rotate 3 (three a b c)) = three a c b := by
  rw [fold_three]
  change three (0 + 0 + a) (0 + c) (b + 0 + 0) = _
  simp

theorem total_three (a b c : ℂ) (h : three a b c ∈ aug) : a + b + c = 0 := by
  change ∑ i, three a b c i = 0 at h
  rw [sum8] at h
  norm_num [three] at h
  linear_combination h

/-- The letter visits the fibre 0,1,3. Its eight translates separate all rows. -/
def test (v : Row) (k : Q) : ℂ := rotate k v 0 + rotate k v 1 + rotate k v 3

theorem recover_zero (v : Row) : 3 * v 0 = test v 0 + test v 1 - test v 2 +
    test v 3 - test v 6 := by
  change 3 * v 0 = (v 0 + v 1 + v 3) + (v 7 + v 0 + v 2) - (v 6 + v 7 + v 1)
    + (v 5 + v 6 + v 0) - (v 2 + v 3 + v 5)
  ring

theorem test_nonzero (v : Row) (hv : v ≠ 0) : ∃ k, test v k ≠ 0 := by
  by_contra! h
  apply hv
  ext i
  have hk (k : Q) : test (rotate (-i) v) k = 0 := by
    have cmp (x : Q) : rotate k (rotate (-i) v) x = rotate (k + -i) v x := by
      simp only [rotate, sub_sub]
    unfold test
    simp only [cmp]
    exact h _
  have he := recover_zero (rotate (-i) v)
  simp only [hk, add_zero, sub_zero] at he
  simpa [rotate] using he

theorem isolate {W} (hW : Invariant W) {a b c : ℂ}
    (hw : three a b c ∈ W) (ha : a ≠ 0) : point 0 - point 1 ∈ W := by
  have hz := total_three a b c (hW.1 hw)
  have hb : three a c b ∈ W := swap_last a b c ▸ fold_mem hW (rotate_mem hW hw 3)
  have hc : three b a c ∈ W := swap_first a b c ▸ fold_mem hW (rotate_mem hW hw 2)
  have hd : three c a b ∈ W := swap_first a c b ▸ fold_mem hW (rotate_mem hW hb 2)
  have eq : (three a b c + three a c b) - (three b a c + three c a b) =
      (3 * a) • (point 0 - point 1) := by
    funext i
    fin_cases i <;> norm_num [three, point] <;>
      first | linear_combination hz | linear_combination -hz
  have h := W.sub_mem (W.add_mem hw hb) (W.add_mem hc hd)
  rw [eq] at h
  exact (W.smul_mem_iff (mul_ne_zero (by norm_num) ha)).mp h

theorem difference {W} (hW : Invariant W) {v : Row} (hv : v ∈ W) (ne : v ≠ 0) :
    point 0 - point 1 ∈ W := by
  obtain ⟨k, hk⟩ := test_nonzero v ne
  have h := fold_mem hW (rotate_mem hW hv k)
  rw [fold_three] at h
  exact isolate hW h hk

#print axioms difference

end Eight

end Cerny103
