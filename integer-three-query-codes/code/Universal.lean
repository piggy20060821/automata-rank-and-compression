/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Recovery

/-!
# Three-query linear locally decodable codes over every field

The statement expands the integer identities, disjointness, nonadaptivity,
the linear encoding map, and the bound on the number of successful seeds.
-/

@[expose] public section

namespace ThreeRead

open Finset
open scoped Classical

universe u

theorem integer_ldc (K : ℕ) (big : 16 < K) :
    ∃ a n m : ℕ, a^2 ≤ 307328 * Nat.log 2 K * Nat.log 2 (Nat.log 2 K) ∧
      0 < m ∧ 8*m = n ∧ n ≤ 2^(2^a) ∧
      ∃ (G : Fin K → Fin n → ℤ) (q : Fin K → Fin m → Fin 3 → Fin n),
        (∀ i p, G i p = 0 ∨ G i p = 1) ∧
        (∀ j b c t u, q j b t = q j c u → b = c ∧ t = u) ∧
        (∀ i j b, G i (q j b 0) - G i (q j b 1) - G i (q j b 2) =
          if i = j then 1 else 0) ∧
        ∀ (F : Type u) [Field F],
          ∃ E : (Fin K → F) →ₗ[F] (Fin n → F), Function.Injective E ∧
            (∀ x p, E x p = ∑ i, G i p • x i) ∧
            ∀ (x : Fin K → F) (y : Fin n → F) (j : Fin K),
              32 * #{p | y p ≠ E x p} ≤ n →
              3*m ≤ 4 * #{b | y (q j b 0) - y (q j b 1) - y (q j b 2) = x j} := by
  obtain ⟨a,n,m,short,pos,size,room,d,ok⟩ := three_queries.{u} K big
  refine ⟨a,n,m,short,pos,size,room,d.G,d.query,d.binary,
    fun _ _ _ _ _ h ↦ d.disjoint h,d.recover,?_⟩
  intro F inst
  exact ⟨d.linear F, (ok F).1, fun _ _ ↦ rfl, (ok F).2⟩

end ThreeRead
