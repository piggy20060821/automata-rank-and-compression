/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Residual132

/-!
# Moving to the residual part in at most one letter per occupied minimum fibre
-/

@[expose] public section

noncomputable section

namespace Cerny132

open Finset Cerny104 Cerny105 Cerny106

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {t u v w f : List A} {C I J R S T Y Z : Finset Q}
    {r i j k K q e B n : ℕ}

theorem leave_back (s : Spin δ C w) (hx : x ∈ C) (hn : x ∉ R)
    (h : run δ w x ∈ R) :
    ∃ a, go δ C [a] = C ∧ ∃ y ∈ C, y ∉ R ∧ δ a y ∈ R := by
  induction w generalizing x with
  | nil => exact (hn h).elim
  | cons a w ih =>
    have p := s a (by simp)
    by_cases b : δ a x ∈ R
    · exact ⟨a,p,x,hx,hn,b⟩
    have g : Fits δ C [a] := p.subset
    exact ih (fun c hc ↦ s c (List.mem_cons_of_mem _ hc)) (g.run hx) b h

theorem spin_one {a : A} (e : go δ C [a] = C) : Spin δ C [a] := by
  intro b h
  rw [List.mem_singleton.mp h]
  exact e

variable [Fintype Q]

theorem Hub.expand (H : Hub δ C r) (ne : R.Nonempty) (sub : R ⊆ C) (bad : ¬ C ⊆ R) :
    ∃ a, go δ C [a] = C ∧ ∃ y ∈ C, y ∉ R ∧ δ a y ∈ R := by
  obtain ⟨x,hx,b⟩ := not_subset.mp bad
  obtain ⟨y,hy⟩ := ne
  obtain ⟨w,s,e⟩ := H.move x hx y (sub hy)
  exact leave_back s hx b (by rwa [e])

theorem Hub.solid_step (H : Hub δ C r) (h : Solid δ C R) (s : Spin δ C w) :
    Solid δ C (R ∪ back δ C w R) := by
  intro x hx z hz
  obtain ⟨c,m⟩ := in_partners.mp hz
  rcases mem_union.mp hx with hr|ha
  · exact mem_union_left _ (h _ hr hz)
  obtain ⟨a,b⟩ := in_back.mp ha
  exact mem_union_right _ (in_back.mpr
    ⟨c,h.apply b (s.fits.run c) (H.carry s a c m)⟩)

namespace Capacity

variable (P : Capacity δ C r K)
include P

theorem gap (h : Solid δ C R) (g : Solid δ C S) (sub : R ⊆ S)
    (hx : x ∈ S) (a : x ∉ R) (b : x ∈ C) :
    R.card + K ≤ S.card := by
  obtain ⟨f,hf⟩ := P.hub.mn.hit
  have rule {y : Q} (hy : y ∈ cell δ C f (run δ f x)) : Together δ y x :=
    ⟨f,(in_cell.mp hy).2⟩
  have d : Disjoint R (cell δ C f (run δ f x)) :=
    disjoint_left.mpr (fun _ hr hy ↦ a (h.apply hr b (rule hy)))
  have u : cell δ C f (run δ f x) ⊆ S :=
    fun _ hy ↦ g.apply hx (cell_sub hy) (rule hy).symm
  rw [← P.cell_size hf x,← card_union_of_disjoint d]
  exact card_le_card (union_subset sub u)

theorem steer (h : Solid δ C R) (sub : R ⊆ C) (ne : R.Nonempty)
    (l : C.card ≤ R.card + j*K) (hz : z ∈ C) :
    ∃ w, Spin δ C w ∧ w.length ≤ j ∧ run δ w z ∈ R := by
  induction j generalizing R with
  | zero =>
    have e := eq_of_subset_of_card_le sub (by simpa using l)
    exact ⟨[],by simp [Spin],le_rfl,by simpa [e] using hz⟩
  | succ j ih =>
    by_cases done : C ⊆ R
    · exact ⟨[],by simp [Spin],Nat.zero_le _,done hz⟩
    obtain ⟨a,e,x,hx,b,c⟩ := P.hub.expand ne sub done
    let S := R ∪ back δ C [a] R
    have s : Solid δ C S := P.hub.solid_step h (spin_one e)
    have u : R ⊆ S := subset_union_left
    have v : S ⊆ C := union_subset sub (filter_subset ..)
    have inc := P.gap h s u (mem_union_right _ (in_back.mpr ⟨hx,c⟩)) b hx
    have price : C.card ≤ S.card + j*K := by
      rw [Nat.succ_mul] at l
      omega
    obtain ⟨w,spin,cost,finish⟩ := ih s v (ne.mono u) price
    rcases mem_union.mp finish with g|g
    · exact ⟨w,spin,cost.trans (Nat.le_succ _),g⟩
    refine ⟨w++[a],?_,by simpa using cost,?_⟩
    · intro d hd
      rcases List.mem_append.mp hd with m|m
      · exact spin _ m
      exact spin_one e _ m
    rw [run_cat]
    exact (in_back.mp g).2

theorem steer_tail (h : Filled δ C K w Y) (a : Fits δ C w)
    (s : ∀ y ∉ Y, mass δ C w y ≤ 1) (j : Y.card < r) (hz : z ∈ C) :
    ∃ v, Spin δ C v ∧ v.length ≤ Y.card ∧ run δ v z ∈ rest δ C w Y := by
  have k := h.count
  have lt := Nat.mul_lt_mul_of_pos_right j P.pos
  rw [← P.size] at lt
  apply P.steer (P.solid_origins h a s) rest_sub _ _ hz
  · exact card_pos.mp (by omega)
  omega

end Capacity

end Cerny132
