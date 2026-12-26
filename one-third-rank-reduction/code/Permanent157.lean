/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Ledger157

/-!
# From compulsory choices to a permanent fibre
-/

@[expose] public section

noncomputable section

namespace Cerny157

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W B Y X S : Finset Q} {a b x y z : Q} {u p v q w : List A}
    {h j k L H M U t s c d n r m i T l g J K : ℕ}
open Cerny156.Rigid Cerny156.Reserve Cerny156.Book Cerny156.Crossing
open Cerny157.Block
variable {F : Finset Q} {e b₀ m₀ a₀ t₀ r₀ ρ κ N P D V : ℕ}

omit [Fintype Q] in
private theorem one_two (nz : F.Nonempty) (few : F.card ≤ 2) :
    ∃ a b : Q, F = {a,b} := by
  rcases eq_or_lt_of_le few with e|e
  · obtain ⟨a,b,_,g⟩ := card_eq_two.mp e
    exact ⟨a,b,g⟩
  obtain ⟨a,g⟩ := card_eq_one.mp (by have := card_pos.mpr nz; omega : F.card = 1)
  exact ⟨a,a,by simp [g]⟩

theorem Ledger.seed (z : Ledger (Fintype.card Q) L ρ U P)
    (ready : P ≤ z.M)
    (sc : TransitiveAction δ) (must : holds δ W U)
    (density : Fintype.card Q ≤ ρ * W.card)
    (win : Window δ 𝒞 h L)
    (common : ∀ ⦃I⦄, 𝒞 I → Required δ I (h+2*L))
    (pair : 𝒞 {a,b}) (pin : Held δ (h+2*L) p x) (cost : p.length ≤ P) :
    ∃ q : List A, q.length ≤ 2*Fintype.card Q ∧ Essential δ (pull δ (q ++ p) x) := by
  have nw : W.Nonempty := by
    have nn := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨x⟩)
    apply card_pos.mp
    by_contra! c
    rw [Nat.eq_zero_of_le_zero c, Nat.mul_zero] at density
    omega
  let F := pull δ p x
  have clique (u : Q) (iu : u ∈ F) (v : Q) (iv : v ∈ F) (ne : u ≠ v) :
      v ∈ net δ 𝒞 p.length u :=
    clash_of_merger _ ne ((in_pull.mp iu).trans (in_pull.mp iv).symm) le_rfl
  have bound := z.time
  have no (y : Q) (e : Clash δ 𝒞
      (graphBudget (Fintype.card Q) z.k z.m (3*Fintype.card Q) z.M U) y y) : False :=
    clear_diagonal sc (hold_lower (h:=h) pin (by omega)) (by omega) y
      ⟨from_clash win e,from_clash win e⟩
  obtain ⟨q,c,few⟩ := local_two (p:=[]) sc must nw z.rpos density z.scale z.log z.marks
    (by simpa using cost.trans ready) no pair clique
  rw [List.append_nil] at few
  have qq : q.length ≤ h+2*L := by unfold graphBudget at bound; omega
  obtain ⟨u,hit⟩ := pin.fibre q qq
  have nF : (F ∩ out δ q).Nonempty := ⟨_,mem_inter.mpr ⟨hit,in_range.mpr ⟨u,rfl⟩⟩⟩
  obtain ⟨y₁,y₂,two⟩ := one_two nF few
  have final := z.permanent sc must density win common pair (hold_lower pin (by omega))
    cost pin.fibre two (fun _ i _ j ↦ (in_pull.mp i).trans (in_pull.mp j).symm) c
  refine ⟨q,c,?_⟩
  intro w
  obtain ⟨b,hb,ib⟩ := not_disjoint_iff.mp (final w)
  obtain ⟨a,rfl⟩ := in_range.mp ib
  exact ⟨a,in_pull.mpr (by simpa only [run_cat,Function.comp_apply] using in_pull.mp hb)⟩

/-- Beyond the seed test every achievable further rank drop can be
performed at a cost independent of the length of the current history. -/
theorem Ledger.drop (z : Ledger (Fintype.card Q) L ρ U P)
    (ready : P ≤ z.M)
    (sc : TransitiveAction δ) (must : holds δ W U)
    (density : Fintype.card Q ≤ ρ * W.card)
    (win : Window δ 𝒞 h L)
    (common : ∀ ⦃I⦄, 𝒞 I → Required δ I (h+2*L))
    (pair : 𝒞 {a,b}) (pin : Held δ (h+2*L) p x) (cost : p.length ≤ P)
    (more : (out δ u).card < (out δ w).card) :
    ∃ v : List A, v.length ≤ P+3*Fintype.card Q ∧
      (out δ (w ++ v)).card < (out δ w).card := by
  obtain ⟨q,l,m⟩ := z.seed ready sc must density win common pair pin cost
  obtain ⟨y,e⟩ := m []
  obtain ⟨v,c,j⟩ := m.rank sc ⟨_,e⟩ (fun _ i ↦ in_pull.mp i)
    w ((out δ w).card-1) ⟨u,by omega⟩
  rw [show (out δ w).card-((out δ w).card-1) = 1 by omega,one_mul,List.length_append] at c
  exact ⟨v,by omega,by omega⟩

#print axioms Ledger.seed
#print axioms Ledger.drop

end Cerny157
