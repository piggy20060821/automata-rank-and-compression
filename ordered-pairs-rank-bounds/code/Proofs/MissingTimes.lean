/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
module
public import Trace114

/-!
# A certificate using the missing merger times of a set

Time slots are zero-based in the formalization. Slot i corresponds to
exact merger distance i+1. The last section verifies a tight finite example.
-/

@[expose] public section
noncomputable section
namespace Cerny114

open Finset Cerny104 Cerny105 Cerny110
variable {Q A : Type*} [DecidableEq Q] [Fintype Q] {δ : A → Q → Q}
    {b L h : ℕ} {Y X : Finset Q} {T E : ℕ → Finset Q} {D : Finset ℕ}

def MissingSlots (δ : A → Q → Q) (Y : Finset Q) (D : Finset ℕ) : Prop :=
  ∀ i ∈ D, ∀ x ∈ Y, ∀ y ∈ Y, MeetBy δ (i+1) x y → MeetBy δ i x y

theorem Trail.missing (g : Trail δ b L T E) (large : 2 ≤ b) (yr : b ≤ Y.card)
    (slots : MissingSlots δ Y D) (before : ∀ i ∈ D, i < L) :
    D.card + (Y.card-b+2).choose 2 ≤ (Fintype.card Q-b+2).choose 2 := by
  classical
  let J := (range L).filter fun i ↦ E i ⊆ Y
  have dis : Disjoint D J := by
    apply disjoint_left.mpr
    intro i hi hj
    have il := before i hi
    have inside : E i ⊆ Y := (mem_filter.mp hj).2
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (g.pair i il)
    have mx : x ∈ E i := by simp [eq]
    have my : y ∈ E i := by simp [eq]
    have c := slots i hi x (inside mx) y (inside my) (g.meet i il x mx y my)
    exact ne (g.hard i il (g.live i il mx) (g.live i il my) c)
  have sub : D ∪ J ⊆ range L := union_subset
    (fun i hi ↦ mem_range.mpr (before i hi)) (filter_subset ..)
  have count := card_le_card sub
  rw [card_union_of_disjoint dis,card_range] at count
  have h := g.discount large yr
  change L+(Y.card-b+2).choose 2 ≤ (Fintype.card Q-b+2).choose 2+J.card at h
  omega

theorem missing_compression (large : 2 ≤ X.card) (yr : X.card ≤ Y.card)
    (drop : ∃ w, (go δ X w).card < X.card)
    (slots : MissingSlots δ Y D) (before : ∀ i ∈ D, i ≤ h)
    (many : (Fintype.card Q-X.card+2).choose 2 < D.card+(Y.card-X.card+2).choose 2) :
    ∃ w : List A, w.length ≤ h ∧ (go δ X w).card < X.card := by
  obtain ⟨w,loss,T,E,g⟩ := trail_exists drop
  refine ⟨w,?_,loss⟩
  by_contra! late
  exact (not_le.mpr many) (g.missing large yr slots (fun i hi ↦ (before i hi).trans_lt late))

namespace Five
abbrev V := Fin 5
def step : Bool → V → V
  | false => ![2,1,3,4,0]
  | true => ![1,0,4,3,4]

def dist : V → V → ℕ := ![
  ![0,5,7,2,7],
  ![5,0,4,3,6],
  ![7,4,0,9,1],
  ![2,3,9,0,8],
  ![7,6,1,8,0]]

private theorem zero_iff : ∀ x y, dist x y = 0 ↔ x = y := by decide
private theorem low : ∀ x y a, dist x y ≤ dist (step a x) (step a y) + 1 := by decide
private theorem descend : ∀ x y, x ≠ y → ∃ a, dist (step a x) (step a y) < dist x y := by decide

theorem distance (x y : V) (t : ℕ) : MeetBy step t x y ↔ dist x y ≤ t := by
  constructor
  · rintro ⟨w,len,m⟩
    suffices dist x y ≤ w.length from this.trans len
    clear len
    induction w generalizing x y with
    | nil => exact Nat.le_zero.mpr ((zero_iff x y).mpr m)
    | cons a w ih =>
      rw [run_cons,run_cons] at m
      exact (low x y a).trans (Nat.succ_le_succ (ih _ _ m))
  · intro len
    induction t generalizing x y with
    | zero =>
      obtain rfl := (zero_iff x y).mp (by omega)
      exact identical ..
    | succ t ih =>
      by_cases e : x=y
      · subst y; exact identical ..
      obtain ⟨a,less⟩ := descend x y e
      obtain ⟨w,l,m⟩ := ih (step a x) (step a y) (by omega)
      exact ⟨a::w, Nat.succ_le_succ l, by simpa using m⟩

def reserveSet : Finset V := {0,2,3,4}
def gaps : Finset ℕ := {2,3,4,5}
def extremal : Finset V := {0,1,4}

theorem certificate : MissingSlots step reserveSet gaps := by
  have a : ∀ i ∈ gaps, ∀ x ∈ reserveSet, ∀ y ∈ reserveSet,
      dist x y ≤ i+1 → dist x y ≤ i := by decide
  intro i hi x hx y hy
  rw [distance,distance]
  exact a i hi x hx y hy

theorem upper (X : Finset V) (sz : X.card = 3) :
    ∃ w, w.length ≤ 5 ∧ (go step X w).card < X.card := by
  have drop : ∃ w, (go step X w).card < X.card := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1 < X.card)
    obtain ⟨w,_,m⟩ := (distance x y (dist x y)).mpr le_rfl
    refine ⟨w,?_⟩
    by_contra! le
    have eq := (go_le step X w).antisymm le
    exact ne ((card_image_iff.mp eq) hx hy m)
  exact missing_compression (by omega) (by rw [sz];decide) drop certificate
    (by decide) (by rw [sz];decide)

theorem sharp :
    (∀ X : Finset V, X.card = 3 → ∃ w : List Bool, w.length ≤ 5 ∧ (go step X w).card < 3) ∧
    extremal.card = 3 ∧ ∀ w : List Bool, (go step extremal w).card < 3 → 5 ≤ w.length := by
  refine ⟨?_,by decide,?_⟩
  · intro X sz
    simpa only [sz] using upper X sz
  intro w hw
  have a : ∀ x ∈ extremal, ∀ y ∈ extremal, dist x y ≤ 4 → x = y := by decide
  have h : Hard step extremal 4 := by
    intro x hx y hy m
    exact a x hx y hy ((distance x y 4).mp m)
  by_contra! less
  have bad := hard_iff.mp h w (by omega)
  have : extremal.card = 3 := by decide
  omega

#print axioms sharp
end Five
#print axioms missing_compression
end Cerny114
