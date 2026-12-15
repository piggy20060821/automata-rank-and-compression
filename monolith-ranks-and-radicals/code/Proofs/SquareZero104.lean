/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RadicalPair104
public import Mathlib.Algebra.Module.Torsion.Free

/-!
# The same two elements certify a square-zero ideal in every faithful span
-/

@[expose] public section

noncomputable section

namespace Cerny104

namespace Sandwich

variable {P K R : Type*} [Monoid P] [Ring R]

def Collision (P : Type*) [Monoid P] :=
  ∃ U : Set P, TwoSided U ∧ ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧
      ((∀ y ∈ U, y*a = y*b) ∨ (∀ y ∈ U, a*y = b*y))

theorem strong_zero {x : R} (h : ∀ z : R, x*z*x = 0) :
    ∀ u ∈ TwoSidedIdeal.span ({x} : Set R),
    ∀ v ∈ TwoSidedIdeal.span ({x} : Set R), u*v = 0 := by
  intro u hu v hv
  have lead : ∀ w, u * w * x = 0 := by
    induction hu using TwoSidedIdeal.span_induction with
    | mem a ha => rw [Set.mem_singleton_iff] at ha; rw [ha]; exact h
    | zero => simp
    | add a b _ _ ha hb => intro w; simp only [add_mul,ha,hb,add_zero]
    | neg a _ ha => intro w; simp only [neg_mul,ha,neg_zero]
    | left_absorb a y _ hy =>
      intro w
      rw [mul_assoc a, mul_assoc a,hy,mul_zero]
    | right_absorb a y _ hy => intro w; rw [mul_assoc y,hy]
  have both : ∀ w, u * w * v = 0 := by
    induction hv using TwoSidedIdeal.span_induction with
    | mem a ha => rw [Set.mem_singleton_iff] at ha; rw [ha]; exact lead
    | zero => simp
    | add a b _ _ ha hb => intro w; simp only [mul_add,ha,hb,add_zero]
    | neg a _ ha => intro w; simp only [mul_neg,ha,neg_zero]
    | left_absorb a y _ hy => intro w; rw [← mul_assoc,mul_assoc u,hy]
    | right_absorb a y _ hy => intro w; rw [← mul_assoc,hy,zero_mul]
  simpa using both 1

theorem strong_mem {x : R} (h : ∀ z : R, x*z*x = 0) : x ∈ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  intro y
  refine ⟨1 - y*x,Ideal.mem_bot.mpr ?_⟩
  rw [sub_mul,one_mul,sub_mul,mul_assoc y x, mul_assoc y,h,mul_zero,
      sub_zero,add_sub_cancel,sub_self]

section
variable [Field K] [Algebra K R] {ρ : P →* R} {U : Set P} {a b : P}

/-- A one-sided collision gives a square-zero difference ideal in any spanning representation. -/
theorem span_zero (span : Submodule.span K (Set.range ρ) = ⊤)
    (ht : TwoSided U) (ha : a ∈ U) (hb : b ∈ U)
    (c : (∀ y ∈ U, y*a = y*b) ∨ (∀ y ∈ U, a*y = b*y)) :
    ∀ z : R, (ρ a - ρ b)*z*(ρ a - ρ b) = 0 := by
  let x := ρ a - ρ b
  intro z
  have hz : z ∈ Submodule.span K (Set.range ρ) := by rw [span]; exact Submodule.mem_top
  change x * z * x = 0
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨t,rfl⟩ := hw
    rcases c with h|h
    · have f (u : P) (hu : u ∈ U) : ρ u * ρ t * x = 0 := by
        have hut : u*t ∈ U := by simpa using ht u hu 1 t
        simp only [x,mul_sub,← map_mul,h (u*t) hut,sub_self]
      rw [show x * ρ t = ρ a * ρ t - ρ b * ρ t from sub_mul _ _ _,sub_mul,f a ha,f b hb,
        sub_zero]
    · have g (u : P) (hu : u ∈ U) : x * (ρ t * ρ u) = 0 := by
        have hut : t*u ∈ U := by simpa using ht u hu t 1
        simp only [x,sub_mul,← map_mul,h (t*u) hut,sub_self]
      rw [mul_assoc,show ρ t * x = ρ t * ρ a - ρ t * ρ b from mul_sub _ _ _,mul_sub,
        g a ha,g b hb,sub_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add,add_mul,ha,hb,add_zero]
  | smul k a _ ha => rw [mul_smul_comm,smul_mul_assoc,ha,smul_zero]

theorem square_zero_certificate (span : Submodule.span K (Set.range ρ) = ⊤)
    (faithful : Function.Injective ρ)
    (ht : TwoSided U) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (c : (∀ y ∈ U, y*a = y*b) ∨ (∀ y ∈ U, a*y = b*y)) :
    ρ a - ρ b ≠ 0 ∧ ρ a - ρ b ∈ Ring.jacobson R ∧
    ∃ L : TwoSidedIdeal R, ρ a - ρ b ∈ L ∧ ∀ u ∈ L, ∀ v ∈ L, u*v = 0 := by
  have h := span_zero span ht ha hb c
  exact ⟨sub_ne_zero.mpr (faithful.ne ne),strong_mem h,
    TwoSidedIdeal.span ({ρ a - ρ b} : Set R), TwoSidedIdeal.subset_span (Set.mem_singleton _),
    strong_zero h⟩

/-- Finite monoids, characteristic zero. The right side uses only the multiplication table. -/
theorem collision_iff [Finite P] [CharZero K] (span : Submodule.span K (Set.range ρ) = ⊤)
    (faithful : Function.Injective ρ) :
    (∃ a b, a ≠ b ∧ ρ a - ρ b ∈ Ring.jacobson R) ↔ Collision P := by
  constructor
  · intro h
    have : HasUniqueDiv R := HasUniqueDiv.of_isTorsionFree K R
    have : Module.Finite K R := ⟨Submodule.fg_def.mpr ⟨_,Set.finite_range ρ,span⟩⟩
    have : IsArtinianRing R := IsArtinianRing.of_finite K R
    obtain ⟨T,ht,x,hx,y,hy,ne,_,c⟩ := radical_collision ρ faithful h
    exact ⟨T,ht,x,hx,y,hy,ne,c⟩
  rintro ⟨T,ht,x,hx,y,hy,ne,c⟩
  exact ⟨x,y,ne,strong_mem (span_zero span ht hx hy c)⟩

#print axioms collision_iff
#print axioms square_zero_certificate

end
end Sandwich

end Cerny104
