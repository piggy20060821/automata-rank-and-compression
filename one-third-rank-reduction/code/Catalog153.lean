/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Library153

/-!
# One common dictionary for maps with different observation horizons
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


def Listed (R : Finset Q) (Dct : Finset (Finset Q)) (g : Q → Q)
    (E C : Finset Q) :=
  ∀ x ∈ traceSet R g C, x ∉ E → (traceSet R g C).image g ∈ Dct

def ReachList (δ : A → Q → Q) (S R : Finset Q) (Z : Q → Finset Q)
    (l H G : ℕ) (Dct : Finset (Finset Q)) :=
  ∀ ⦃h⦄, l ≤ h → h ≤ H → ∀ ⦃g⦄, SoundAt δ S R Z g h →
    ∃ E : Finset Q, E.card ≤ G ∧ ∀ ⦃C⦄, Seen δ S h C → Listed R Dct g E C

def baseCost (n d K : ℕ) := n*(2*d+1)^K+1

theorem list_cover (b : ∀ x ∈ R, (block R Z x).card ≤ K)
    (cover : Covered δ S l)
    (occ : ∀ ⦃C⦄, Seen δ S H C → (C ∩ F).card + t*K ≤ d)
    (many : Fintype.card Q ≤ F.card + t*e) :
    ∃ Dct : Finset (Finset Q), Dct.card ≤ (t+1)*baseCost (Fintype.card Q) d K ∧
      ∅ ∈ Dct ∧ (∀ x, {x} ∈ Dct) ∧ ReachList δ S R Z l H (e*K*K) Dct := by
  induction t using Nat.strong_induction_on generalizing H F with
  | h t ih =>
    obtain ⟨L₀,a⟩ := probes (δ:=δ) (S:=S) (F:=F) (d:=d) (H:=H)
      (fun _ c ↦ (Nat.le_add_right ..).trans (occ c))
    let I := library L₀ K
    have cost : I.card ≤ baseCost (Fintype.card Q) d K := library_cost a K
    have close : ∀ ⦃h⦄, l ≤ h → h ≤ H → ∀ ⦃g⦄, SoundAt δ S R Z g h →
        (R.image g \ F).card ≤ e → ∃ E : Finset Q, E.card ≤ e*K*K ∧
          ∀ ⦃C⦄, Seen δ S h C → Listed R I g E C := by
      intro h lh hs g ok sm
      refine ⟨_,fringe_size b ok (covers_later cover lh) sm,?_⟩
      exact fun _ c _ m p ↦ enters a hs b ok c m p
    let miss := fun h ↦ l ≤ h ∧ ∃ g,
      SoundAt δ S R Z g h ∧ e < (R.image g \ F).card
    have rest : ∃ J : Finset (Finset Q), J.card ≤ t*baseCost (Fintype.card Q) d K ∧
        ∀ ⦃h⦄, h ≤ H → miss h → l ≤ h → ∀ ⦃g⦄, SoundAt δ S R Z g h →
          ∃ E : Finset Q, E.card ≤ e*K*K ∧ ∀ ⦃C⦄, Seen δ S h C → Listed R J g E C := by
      by_cases c : ∃ j ≤ H, miss j
      · obtain ⟨h,hh,⟨_,g,ok,m⟩,top⟩ := peak miss c
        cases t with
        | zero =>
          rw [Nat.zero_mul,Nat.add_zero] at many
          have q : F = univ :=
            eq_of_subset_of_card_le (subset_univ _) (by rwa [card_univ])
          obtain ⟨y,p⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le e) m)
          exact ((mem_sdiff.mp p).2 (q.symm ▸ mem_univ y)).elim
        | succ t =>
          have u : ∀ ⦃C⦄, Seen δ S h C → (C ∩ F).card + (t+1)*K ≤ d := by
            rintro _ ⟨v,p,rfl⟩
            exact occ ⟨_,p.trans hh,rfl⟩
          obtain ⟨y,z⟩ := union_build b ok u many m
          obtain ⟨J,s,_,_,r⟩ := ih t (by omega) z y
          exact ⟨J,s,fun _ p c e ↦ r e (top _ p c)⟩
      exact ⟨∅,by simp,fun h p u ↦ (c ⟨h,p,u⟩).elim⟩
    obtain ⟨J,s,r⟩ := rest
    refine ⟨I ∪ J,?_,mem_union_left _ (mem_insert_self ..),
      fun x ↦ mem_union_left _ (single_mem _),?_⟩
    · rw [Nat.succ_mul,Nat.add_comm]
      exact (card_union_le ..).trans (Nat.add_le_add cost s)
    intro h lh hs g ok
    by_cases m : (R.image g \ F).card ≤ e
    · obtain ⟨E,z,k⟩ := close lh hs ok m
      exact ⟨E,z,fun _ c _ u p ↦ mem_union_left _ (k c _ u p)⟩
    obtain ⟨E,z,k⟩ := r hs ⟨lh,g,ok,lt_of_not_ge m⟩ lh ok
    exact ⟨E,z,fun _ c _ u p ↦ mem_union_right _ (k c _ u p)⟩

#print axioms list_cover


/-- The exception set depends on the map and is held fixed as the horizon varies. -/
structure Guide (δ : A → Q → Q) (S R : Finset Q) (Z : Q → Finset Q)
    (l H G : ℕ) (Dct : Finset (Finset Q)) (Exc : (Q → Q) → Finset Q) : Prop where
  constant : ∅ ∈ Dct
  single : ∀ x, {x} ∈ Dct
  few : ∀ g, (Exc g).card ≤ G
  names : ∀ ⦃h⦄, l ≤ h → h ≤ H → ∀ ⦃g⦄, SoundAt δ S R Z g h →
    ∀ ⦃C⦄, Seen δ S h C → Listed R Dct g (Exc g) C

def expense (n m K : ℕ) := (m+1)*baseCost n (m*K) K

theorem guide_exists (b : ∀ x ∈ R, (block R Z x).card ≤ K)
    (cover : Covered δ S l) (many : Fintype.card Q ≤ m*e) (H : ℕ) :
    ∃ Dct : Finset (Finset Q), Dct.card ≤ expense (Fintype.card Q) m K ∧
      ∃ Exc, Guide δ S R Z l H (e*K*K) Dct Exc := by
  obtain ⟨Dct,c,a,s,r⟩ := list_cover (F:=∅) (H:=H) (d:=m*K) (t:=m) (e:=e)
    b cover (by simp) (by simpa using many)
  have one (g : Q → Q) : ∃ E : Finset Q, E.card ≤ e*K*K ∧
      ∀ ⦃h⦄, l ≤ h → h ≤ H → SoundAt δ S R Z g h →
        ∀ ⦃C⦄, Seen δ S h C → Listed R Dct g E C := by
    let p := fun h ↦ l ≤ h ∧ SoundAt δ S R Z g h
    by_cases u : ∃ h ≤ H, p h
    · obtain ⟨h,c,⟨j,t⟩,w⟩ := peak p u
      obtain ⟨E,q,e⟩ := r j c t
      refine ⟨E,q,?_⟩
      rintro i z d b _ ⟨v,n,rfl⟩
      exact e ⟨_,n.trans (w i d ⟨z,b⟩),rfl⟩
    exact ⟨∅,by simp,fun h z c t ↦ (u ⟨h,c,z,t⟩).elim⟩
  choose Exc col p using one
  exact ⟨Dct,c,Exc,a,s,col,fun _ z u g t ↦ p g z u t⟩

#print axioms guide_exists

end Cerny153
