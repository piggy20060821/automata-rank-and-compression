/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RigidActual156

/-!
# Conflict relations for arbitrary finite transformation actions
-/

@[expose] public section

noncomputable section

namespace Cerny157

namespace Gauge

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W B Y X S : Finset Q} {a b x y z : Q} {u p v q w : List A}
    {h j k L H M U t s c d n r m i T l g J K : ℕ}

/-- Time increases the relation. Letter pullback costs one, including
a merger of distinct sources. Diagonals are allowed past a useful horizon. -/
structure Law {Q A : Type*} (δ : A → Q → Q) where
  rel : ℕ → Q → Q → Prop
  sym : ∀ ⦃j x y⦄, rel j x y → rel j y x
  mono : ∀ ⦃j t x y⦄, j ≤ t → rel j x y → rel t x y
  coll : ∀ a ⦃x y⦄, x ≠ y → δ a x = δ a y → rel 1 x y
  back : ∀ a ⦃j x y⦄, rel j (δ a x) (δ a y) → rel (j+1) x y

variable {R : Law δ}

omit [Fintype Q] [DecidableEq Q] in
theorem Law.preimage (e : R.rel t (run δ u x) (run δ u y)) :
    R.rel (u.length+t) x y := by
  induction u generalizing x y with
  | nil => simpa using e
  | cons a u ih =>
    have z := R.back a (ih (x:=δ a x) (y:=δ a y) e)
    exact R.mono (by rw [List.length_cons]; omega) z

def adj (δ : A → Q → Q) (R : Law δ) (t : ℕ) (x : Q) :=
  univ.filter (fun y ↦ R.rel t x y)

omit [DecidableEq Q] in
theorem member : y ∈ adj δ R t x ↔ R.rel t x y := by simp [adj]

omit [DecidableEq Q] in
theorem adj_mono (e : t ≤ L) (x : Q) : adj δ R t x ⊆ adj δ R L x :=
  fun _ m ↦ member.mpr (R.mono e (member.mp m))

omit [DecidableEq Q] in
theorem adj_pulls (δ : A → Q → Q) (R : Law δ) (t : ℕ) :
    Pulls δ (adj δ R t) (adj δ R (t+1)) := by
  constructor
  · intro a x y ne eq
    exact member.mpr (R.mono (by omega) (R.coll a ne eq))
  intro a x y e
  exact member.mpr (R.back a (member.mp e))

omit [DecidableEq Q] in
theorem adj_lift (m : run δ w y ∈ adj δ R t (run δ w x))
    (len : t + w.length ≤ L) : y ∈ adj δ R L x :=
  member.mpr (R.mono (by omega : w.length + t ≤ L) (Law.preimage (member.mp m)))

theorem adj_onto (δ : A → Q → Q) (R : Law δ) (x : Q) (len : t + w.length ≤ L) :
    adj δ R t (run δ w x) ∩ out δ w ⊆ go δ (adj δ R L x) w := by
  intro y m
  obtain ⟨h,p⟩ := mem_inter.mp m
  obtain ⟨z,rfl⟩ := in_range.mp p
  exact mem_go.mpr ⟨z,adj_lift h len,rfl⟩

def Link (R : Law δ) (a b : Q) :=
  ∀ ⦃t x y⦄, R.rel t a x → R.rel t b y → R.rel t x y

omit [DecidableEq Q] in
theorem bridge (pair : Link R a b) (m : x ∈ adj δ R t a) (j : y ∈ adj δ R t b) :
    y ∈ adj δ R t x := member.mpr (pair (member.mp m) (member.mp j))

open Cerny156.Rigid

def physical (win : Window δ 𝒞 h L) : Law δ where
  rel := Mutual δ h L
  sym _ _ _ e := e.flip
  mono _ _ _ _ l e := e.more l
  coll a _ _ ne eq := merge_edge (u:=[a]) win ne eq
  back a j x y e := (Mutual.pull (u:=[a]) (x:=x) (y:=y) e).more
    (by rw [List.length_singleton]; omega)

theorem physical_link (win : Window δ 𝒞 h L) (pair : 𝒞 {a,b}) :
    Link (physical win) a b := by
  intro t x y hx hy
  change Mutual δ h L t x y
  simpa only [List.append_nil, List.length_nil, Nat.zero_add] using resolve_physical (q:=[]) (u:=[]) (x:=a) (y:=b) (z:=x) (w:=y) (t:=t) win pair
    inter_subset_left (Mutual.flip hx) (Mutual.flip hy)

#print axioms physical_link

end Gauge

end Cerny157
