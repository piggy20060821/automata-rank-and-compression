/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Frame153
public import Propagate153

/-!
# A finite presence theorem with no restriction on the letters
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}


/-- The admissible response to a single chosen label suffices. -/
theorem established (sc : TransitiveAction δ) (ne : S.Nonempty)
    (start : Starts (Seen δ S H) 𝒢 R Z k K)
    (label : x ∈ R) (eq : Z x = out δ u) (fib : ∀ y, run δ u y = x → y ∈ S)
    (many : Fintype.card Q ≤ m*e)
    (time : Fintype.card Q - 1 + expense (Fintype.card Q) m K + (t+1) ≤ H)
    (count : (Fintype.card Q * Fintype.card Q) * (e*K*K) ≤ (t+1)*j)
    (budget : 1 + e*K*K + j ≤ k) : Essential δ S := by
  have co : Covered δ S (Fintype.card Q-1) := by
    intro y
    obtain ⟨v,d,r⟩ := Cerny149.cover sc ne y
    exact ⟨_,⟨v,d,rfl⟩,r⟩
  apply essential_of_alone sc ne fib
  intro w c a y b d
  rw [← eq] at b
  have r := transfer start co many time ((Nat.mul_le_mul_right _ c).trans count) budget
  exact r.sole x (mem_inter.mpr ⟨label,a⟩) y
    (mem_inter.mpr ⟨start.sub _ label b,d⟩) b

/-- The parameters bound the actual cost of the frame, the queries and the tests. -/
theorem presence (sc : TransitiveAction δ) (ne : S.Nonempty)
    (col : collapse δ v S z) (cost : Fintype.card Q-1+v.length ≤ B)
    (req : Required δ S J) (maxi : MaximalWithin δ S J)
    (thin : Fintype.card Q ≤ q*K) (many : Fintype.card Q ≤ m*e)
    (clock : Fintype.card Q-1 + expense (Fintype.card Q) m (K+1) + (t+1) ≤ H)
    (count : Fintype.card Q * Fintype.card Q * (e*(K+1)*(K+1)) ≤ (t+1)*j)
    (budget : 1 + e*(K+1)*(K+1) + j ≤ k)
    (time : (q+(k+2))*B + H + v.length ≤ J) : Essential δ S := by
  obtain ⟨R,Z,⟨x,l⟩,s,r⟩ :=
    prepare sc ne col cost req maxi (H:=H) (k:=k) (by omega) thin le_rfl time
  obtain ⟨u,a,b⟩ := r x l
  exact established sc ne s l a b many clock count budget

#print axioms presence

end Cerny153
