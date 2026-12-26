/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RigidGrowth156

/-!
# A conditional pair at the end of one short word
-/

@[expose] public section

noncomputable section

namespace Cerny156.Rigid

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Finset Q → Prop} {W B Y : Finset Q} {a b x y z : Q} {u p v q w : List A}
  {h j k L H M U t s c d n r : ℕ}

variable {m : ℕ}

def Separated (δ : A → Q → Q) (h L d : ℕ) (x y : Q) : Prop :=
  ∀ p : List A, p.length + d ≤ L → Held δ h p x → y ∉ out δ p

theorem from_clash (g : Window δ 𝒞 h L) (rel : Clash δ 𝒞 d x y) :
    Separated δ h L d x y :=
  fun _ time hit ↦ rel.exclude g time hit

/-- Binary resolution after a common suffix. The suffix is paid once,
regardless of the numbers of preimages in the two fibres. -/
theorem suffix_resolve (g : Window δ 𝒞 h L) (use : 𝒞 B)
    (two : B ∩ out δ q ⊆ {a,b})
    (one : Separated δ h L d (run δ q x) a)
    (other : Separated δ h L d b (run δ q y)) :
    Separated δ h L (q.length + d) x y := by
  intro p time hit iy
  have jl : (p ++ q).length + d ≤ L := by rw [List.length_append]; omega
  have lost := one _ jl (hit.append q)
  have hold : Held δ h (p ++ q) b := by
    apply g.last_pin use (by omega)
    intro z iz zb ip
    have i := two (mem_inter.mpr ⟨iz, (show out δ (p ++ q) ⊆ out δ q by
      rw [out_append]; exact go_sub ..) ip⟩)
    rcases mem_insert.mp i with rfl | s
    · exact lost ip
    · exact zb (mem_singleton.mp s)
  exact other _ jl hold (after iy q)

/-- A common short suffix q (chosen before X) makes every independent
X miss the two prescribed labels after one genuine short input ending
in q. The alternative is a permanently present set merged by q ++ p. -/
theorem binary_growth (sc : TransitiveAction δ) (must : holds δ W U)
    (nw : W.Nonempty) (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (km : 64*r ≤ k) (mn : Fintype.card Q < 2^m)
    (money : frameBudget r k (3*Fintype.card Q) ≤ U)
    (no : ∀ y, ¬ Clash δ 𝒞 (graphBudget (Fintype.card Q) k m
      (3*Fintype.card Q) p.length U) y y)
    (pair : 𝒞 {a,b})
    (coal : ∀ x ∈ B, ∀ y ∈ B, run δ p x = run δ p y)
    (lower : ∀ q : List A, q.length ≤ 2*Fintype.card Q → 2 ≤ (B ∩ out δ q).card) :
    ∃ (q : List A) (x y : Q), q.length ≤ 2*Fintype.card Q ∧ x ≠ y ∧
       B ∩ out δ q = {x,y} ∧
       ((∀ w : List A, ¬ Disjoint B (out δ (w ++ q))) ∨
       (∀ X : Finset Q,
         (∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∀ v : List A,
           v.length ≤ (Fintype.card Q-1) + q.length + p.length →
           run δ v a ≠ run δ v b) →
         ∃ u : List A, u.length ≤ Fintype.card Q - 1 ∧
           x ∉ go δ X (u ++ q) ∧ y ∉ go δ X (u ++ q))) := by
  have clique (x : Q) (ix : x ∈ B) (y : Q) (iy : y ∈ B) (ne : x ≠ y) :
      y ∈ net δ 𝒞 p.length x := clash_of_merger _ ne (coal x ix y iy) le_rfl
  obtain ⟨q, ql, few⟩ := local_two sc must nw rp density km mn money
    (h := p.length) (p := []) (by simp) no pair clique
  rw [List.append_nil] at few
  obtain ⟨x, y, neq, eq⟩ := card_eq_two.mp (few.antisymm (lower q ql))
  refine ⟨q, x, y, ql, neq, eq, ?_⟩
  by_cases e : ∃ w : List A, Disjoint B (out δ (w ++ q))
  · right
    intro X free
    obtain ⟨u, ul, miss⟩ := miss_block e coal free
    have sub : ({x,y} : Finset Q) ⊆ B := eq ▸ inter_subset_left
    exact ⟨u, ul, fun yx ↦ disjoint_left.mp miss (sub (by simp : x ∈ ({x,y} : Finset Q))) yx,
      fun yy ↦ disjoint_left.mp miss (sub (by simp : y ∈ ({x,y} : Finset Q))) yy⟩
  · exact .inl (not_exists.mp e)

#print axioms suffix_resolve
#print axioms binary_growth

end Cerny156.Rigid
