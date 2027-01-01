/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PairBasics

/-!
# An exact numbering from the physical pair distance
-/

@[expose] public section

namespace Cerny206.Wide

open Function Cerny104 Cerny202.Pressure Finset

variable {Q A : Type*} {δ : A → Q → Q} {x y p q : Q} {k t : ℕ}

/-- The two ways of matching the endpoints of an unordered pair. -/
def Match (x y p q : Q) : Prop := (x = p ∧ y = q) ∨ (x = q ∧ y = p)

theorem Match.flip (h : Match x y p q) : Match x y q p := h.symm

theorem Match.back (h : Match x y p q) : Match p q x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem Match.map (h : Match x y p q) (f : Q → Q) : Match (f x) (f y) (f p) (f q) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem Match.symmLeft (h : Match x y p q) : Match y x p q := h.back.flip.back

theorem Match.left (h : Match x y p q) : x = p ∨ x = q :=
  h.imp And.left And.left

theorem Match.right (h : Match x y p q) : y = p ∨ y = q := h.symmLeft.left

theorem match_pair [DecidableEq Q] (h : ({x,y} : Finset Q) = {p,q}) (ne : x ≠ y) :
    Match x y p q := by
  have l : x ∈ ({p,q} : Finset Q) := h ▸ (by simp : x ∈ ({x,y} : Finset Q))
  have r : y ∈ ({p,q} : Finset Q) := h ▸ (by simp : y ∈ ({x,y} : Finset Q))
  simp only [mem_insert, mem_singleton] at l r
  rcases l with l | l <;> rcases r with r | r
  · exact (ne (l.trans r.symm)).elim
  · exact .inl ⟨l,r⟩
  · exact .inr ⟨l,r⟩
  · exact (ne (l.trans r.symm)).elim

theorem exact_unique (h : ExactPair δ x y k) (g : ExactPair δ x y t) : k = t := by
  obtain ⟨v, hv, ev⟩ := h.1
  obtain ⟨w, hw, ew⟩ := g.1
  exact le_antisymm ((h.2 w ew).trans hw.le) ((g.2 v ev).trans hv.le)

theorem exact_diagonal (δ : A → Q → Q) (x : Q) : ExactPair δ x x 0 :=
  ⟨⟨[],rfl,rfl⟩, fun _ _ ↦ Nat.zero_le _⟩

theorem exact_reverse (h : ExactPair δ x y k) : ExactPair δ y x k := by
  obtain ⟨w, hw, ew⟩ := h.1
  exact ⟨⟨w,hw,ew.symm⟩, fun v hv ↦ h.2 v hv.symm⟩

theorem exact_match (h : ExactPair δ x y k) (m : Match x y p q) : ExactPair δ p q k := by
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · exact exact_reverse h

/-- The existence of one pair at the full distance gives one unordered pair at every
positive distance. This part permits an arbitrary alphabet. -/
theorem numbered [Fintype Q] (h : ExactPair δ x y ((Fintype.card Q).choose 2)) :
    ∃ d : Q → Q → ℕ, (∀ a b, ExactPair δ a b (d a b)) ∧
      ∀ {a b c e}, a ≠ b → d a b = d c e → Match a b c e := by
  classical
  let n := (Fintype.card Q).choose 2
  have row (i : Fin n) : ∃ a b : Q, ExactPair δ a b (i.val + 1) :=
    h.descend i.isLt
  choose a b good using row
  let P (i : Fin n) := ({a i,b i} : Finset Q)
  have cov : Set.SurjOn P ↑(univ : Finset (Fin n))
      ↑((univ : Finset Q).powersetCard 2) := by
    apply surjOn_of_injOn_of_card_le
    · intro i _
      exact mem_powersetCard.mpr ⟨subset_univ _, card_pair ((good i).ne (by omega))⟩
    · intro i _ j _ e
      have eq := exact_unique (exact_match (good i)
        (match_pair e ((good i).ne (by omega)))) (good j)
      exact Fin.ext (by omega)
    simp [n]
  have rep (r s : Q) (ne : r ≠ s) : ∃ i, Match (a i) (b i) r s := by
    obtain ⟨i, _, e⟩ := cov (a := ({r,s} : Finset Q))
      (mem_powersetCard.mpr ⟨subset_univ _, card_pair ne⟩)
    exact ⟨i, match_pair e ((good i).ne (by omega))⟩
  have all (r s : Q) : ∃ l, ExactPair δ r s l := by
    by_cases e : r = s
    · subst s
      exact ⟨_,exact_diagonal δ r⟩
    obtain ⟨i, m⟩ := rep r s e
    exact ⟨_, exact_match (good i) m⟩
  choose d hd using all
  refine ⟨d, hd, ?_⟩
  intro r s u v ne e
  obtain ⟨i, hi⟩ := rep r s ne
  have di := exact_unique (hd r s) (exact_match (good i) hi)
  have uv := hd u v
  rw [← e, di] at uv
  obtain ⟨j, hj⟩ := rep u v (uv.ne (by omega))
  have eq := exact_unique uv (exact_match (good j) hj)
  have ij : i = j := Fin.ext (by omega)
  subst j
  rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hj
  · exact hj.symmLeft

#print axioms numbered

end Cerny206.Wide
