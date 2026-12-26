/-
A local corollary for author review.  Uses only the accompanying avoidance project.
-/
module

public import Density166

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Pressure Cerny104
open scoped Classical

/-- The target set P has exactly p elements, chosen before any input.
A word succeeds as soon as it omits ONE member, of its own choice.
The upper bound is for this constructed example. -/
theorem exact_target_size (n p : ℕ) (hp : 1 ≤ p) (hp' : p ≤ n)
    (hd : 1280 ≤ n - p + 1) :
    ∃ (Q : Type) (_ : Fintype Q) (δ : Bool → Q → Q) (P : Finset Q),
      Fintype.card Q = n ∧ P.card = p ∧
      (∀ x y, ∃ w, run δ w x = y) ∧
      (∀ x y, ∃ w : List Bool, 2*w.length ≤ 3*n ∧ run δ w x = run δ w y) ∧
      (∃ w : List Bool, w.length ≤ (n-1)^2 ∧ ∃ z, ∀ x, run δ w x = z) ∧
      (∃ w : List Bool, w.length^2 ≤ (n-p+1)^3 ∧
        ∃ y ∈ P, ∀ x, run δ w x ≠ y) ∧
      (∀ w : List Bool, (∃ y ∈ P, ∀ x, run δ w x ≠ y) →
        (n-p+1)^3 ≤ 1280^3 * Nat.log 2 (n-p+1) * w.length^2) := by
  obtain ⟨V,m,L,g⟩ := shape 2 (n-p+1) (by decide) hd
  have u := g.basics
  have e := g.size
  let K := L + (p-1)
  have kp : p ≤ K := by unfold K; omega
  have total : 40*m+K = n := by unfold K; omega
  have pair : 2*(K+78*m+1) ≤ 3*n := by unfold K; omega
  have : NeZero m := ⟨u.1.ne'⟩
  have : NeZero K := ⟨by omega⟩
  obtain ⟨σ,Y,hy,_,hg⟩ := all_orders g.square g.side u.2.2.1 u.2.2.2.1
  let δ := act σ.val Y K
  let pin : Fin p → State m K := fun i ↦ q m ⟨i.val,lt_of_lt_of_le i.isLt kp⟩
  have inj : Function.Injective pin := by
    intro i j h
    have z : (⟨i.val,lt_of_lt_of_le i.isLt kp⟩ : Fin K) =
        ⟨j.val,lt_of_lt_of_le j.isLt kp⟩ := Sum.inl.inj h
    exact Fin.ext (congrArg (fun u : Fin K ↦ u.val) z)
  let P := univ.image pin
  have cnt : P.card = p := by
    unfold P
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have eq : Fintype.card (State m K) = n := (state_card _ _).trans total
  obtain ⟨w,hw,z,hz⟩ := reset_cerny K σ.val hy
  rw [eq] at hw
  refine ⟨State m K,inferInstance,δ,P,eq,cnt,connected _ hy,?_,⟨w,hw,z,hz⟩,?_,?_⟩
  · intro x y
    obtain ⟨v,h,f⟩ := linear_pair σ.val hy x y
    exact ⟨v,(Nat.mul_le_mul_left 2 h).trans pair,f⟩
  · obtain ⟨v,h,f⟩ := avoid_zero K σ.val hy g.square.le
    have zero : q m (0 : Fin K) ∈ P := by
      exact mem_image.mpr ⟨⟨0,hp⟩,mem_univ _,rfl⟩
    exact ⟨v,g.upper_price (by omega),q m 0,zero,f⟩
  · rintro v ⟨y,hy',f⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy'
    apply g.avoid_price
    by_contra! bad
    obtain ⟨x,r⟩ := all_pins σ.property hg v bad
      (⟨i.val,lt_of_lt_of_le i.isLt kp⟩ : Fin K)
    exact f x r

#print axioms exact_target_size

end Cerny166
