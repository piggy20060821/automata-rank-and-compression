/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Play152

/-!
# Per-letter exclusion with no hypothesis on the defects of the other letters
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}

open Cerny110

def bill (n d K L q m t B : ℕ) := (price n d K L q m + t)*B + 7*n

theorem frame (sc : TransitiveAction δ)
    (g : Game (Seen δ S (6*n)) (Ready δ B D)) (x : Q)
    (nn : Fintype.card Q ≤ n) (pack : n ≤ t*K) (time : (s+t)*B ≤ D) :
    ∃ R, Ready δ B (D+n) s R ∧ Sparse (Seen δ S (5*n)) R K ∧ x ∈ R := by
  have h : Ready δ B D (s+t) univ := ⟨[],by simpa using time,by simp [out]⟩
  have k : (univ : Finset Q).card ≤ t*K := by rw [card_univ];exact nn.trans pack
  obtain ⟨Y,⟨u,b,rfl⟩,_,c⟩ := g.thin h k
  obtain ⟨w,l,e⟩ := sc.short (run δ u x) x
  refine ⟨go δ (out δ u) w,⟨u++w,by rw [List.length_append];omega,(out_append ..).symm⟩,
    sparse_push c w (by omega),?_⟩
  exact e ▸ run_mem (U:=out δ u) (run_mem (mem_univ x) δ u) δ w

theorem physical (sc : TransitiveAction δ) (ne : S.Nonempty) (col : collapse δ v S z)
    (nn : Fintype.card Q ≤ n) (pl : 0 < L) (pq : 0 < q)
    (pack : n ≤ t*K) (many : n ≤ m*L)
    (cost : Fintype.card Q - 1 + v.length ≤ B)
    (req : Required δ S J) (rig : Rigid δ S U V)
    (time : bill n d K L q m t B ≤ J) (limit : bill n d K L q m t B + v.length ≤ V)
    (dA : (holes δ a).card ≤ d)
    (m₀ : f ∈ Cerny151.zone δ S) (a₀ : Away δ a f) (p : 0 ≤ f) :
    f = 0 := by
  funext x
  have pos : 0 < n := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨x⟩) nn
  let D := (price n d K L q m + t)*B
  have c : D + 7*n ≤ J := time
  have l : D + 7*n + v.length ≤ V := limit
  have h : Game (Seen δ S (6*n)) (Ready δ B D) :=
    play sc ne col req rig (by omega) cost (by omega) (by omega)
  obtain ⟨R,r,s,u⟩ := frame sc h x nn pack
    (s:=price n d K L q m) (by exact le_rfl)
  have g : Game (Seen δ S (5*n)) (Ready δ B (D+n)) :=
    play sc ne col req rig (by omega) cost (by omega) (by omega)
  exact kills g nn pos pl pq many dA s r u m₀ a₀ p

#print axioms physical

end Cerny152
