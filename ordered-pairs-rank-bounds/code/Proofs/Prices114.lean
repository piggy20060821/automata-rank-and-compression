/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Start114

/-!
# Seven exact polynomial certificates for the five corank ranges
-/

@[expose] public section

noncomputable section

namespace Cerny114

def quota (n : ℚ) : ℚ := 12997*n^3/90000

def area1 (n c : ℚ) : ℚ :=
  n*(bottom n (n-c) + c^3/2 + (n/2-c)*c^2) - 25*c^4/21

def area2 (n c : ℚ) : ℚ :=
  bottom n (n-c) + c^3/2 + (n/2-21*n/50)*c^2 + (21*n/50)*(21*n/50-c)^2/2

def area3 (n c : ℚ) : ℚ :=
  bottom n (n-c) + c^3/2 + n*(n/2-c)^2/4

def area4 (n c : ℚ) : ℚ :=
  bottom n (n-c) + c^2*(2*n-c)/8 + n*(n/2-c)^2/4

def area5 (n c : ℚ) : ℚ :=
  bottom n (n-c) + c*(n-c)*(n+c)/8

variable {n c : ℚ}

theorem price1 (lo : 0 ≤ c) (hi : c ≤ n/8) : area1 n c ≤ n*quota n := by
  have y := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  rw [show n*quota n - area1 n c =
      1024/39375*(n/8-c)^4 +
      1177696/39375*c*(n/8-c)^3 +
      115964/1875*c^2*(n/8-c)^2 +
      430031/11250*c^3*(n/8-c) +
      586823/78750*c^4 by
    unfold quota area1 bottom
    ring]
  positivity

theorem price2 (lo : n/8 ≤ c) (hi : c ≤ 3*n/16) : area1 n c ≤ n*quota n := by
  have x := sub_nonneg.mpr lo
  have y := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  rw [show n*quota n - area1 n c =
      4694584/39375*(3*n/16-c)^4 +
      16126636/39375*(c-n/8)*(3*n/16-c)^3 +
      6311318/13125*(c-n/8)^2*(3*n/16-c)^2 +
      1281223/5625*(c-n/8)^3*(3*n/16-c) +
      1513534/39375*(c-n/8)^4 by
    unfold quota area1 bottom
    ring]
  positivity

theorem price3 (lo : 3*n/16 ≤ c) (hi : c ≤ n/4) : area1 n c ≤ n*quota n := by
  have x := sub_nonneg.mpr lo
  have y := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  rw [show n*quota n - area1 n c =
      1513534/39375*(n/4-c)^4 +
      3139711/39375*(c-3*n/16)*(n/4-c)^3 +
      68924/1875*(c-3*n/16)^2*(n/4-c)^2 +
      419536/39375*(c-3*n/16)^3*(n/4-c) +
      645184/39375*(c-3*n/16)^4 by
    unfold quota area1 bottom
    ring]
  positivity

theorem price4 (lo : n/4 ≤ c) (hi : c ≤ 3*n/10) : area2 n c ≤ quota n := by
  have x := sub_nonneg.mpr lo
  have y := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  rw [show quota n - area2 n c =
      156973/126000*(3*n/10-c)^3 +
      50687/3000*(c-n/4)*(3*n/10-c)^2 +
      27571/1500*(c-n/4)^2*(3*n/10-c) +
      5063/2250*(c-n/4)^3 by
    unfold quota area2 bottom
    ring]
  positivity

theorem price5 (lo : 3*n/10 ≤ c) (hi : c ≤ 2*n/5) : area3 n c ≤ quota n := by
  have x := sub_nonneg.mpr lo
  have y := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  rw [show quota n - area3 n c =
      1819/3600*(2*n/5-c)^3 +
      5021/600*(c-3*n/10)*(2*n/5-c)^2 +
      2719/300*(c-3*n/10)^2*(2*n/5-c) +
      2267/3150*(c-3*n/10)^3 by
    unfold quota area3 bottom
    ring]
  positivity

theorem price6 (lo : 2*n/5 ≤ c) (hi : c ≤ n/2) : area4 n c ≤ quota n := by
  have x := sub_nonneg.mpr lo
  have y := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  rw [show quota n - area4 n c =
      2267/3150*(n/2-c)^3 +
      2207/420*(c-2*n/5)*(n/2-c)^2 +
      4831/840*(c-2*n/5)^2*(n/2-c) +
      6857/5040*(c-2*n/5)^3 by
    unfold quota area4 bottom
    ring]
  positivity

theorem price7 (lo : n/2 ≤ c) (hi : c ≤ n) : area5 n c ≤ quota n := by
  have x := sub_nonneg.mpr lo
  have y := sub_nonneg.mpr hi
  apply sub_nonneg.mp
  rw [show quota n - area5 n c =
      6857/630000*(n-c)^3 +
      1747/3750*(c-n/2)*(n-c)^2 +
      5497/3750*(c-n/2)^2*(n-c) +
      12997/11250*(c-n/2)^3 by
    unfold quota area5 bottom
    ring]
  positivity

end Cerny114
