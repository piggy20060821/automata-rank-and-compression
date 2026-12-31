/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Exit104

/-!
# Forward balls and growth before a loss
-/

@[expose] public section

noncomputable section

namespace Cerny105

open Finset Cerny104

variable {X A : Type*} [DecidableEq X] {δ : A → X → X}
    {U V : Finset X} {x : X} {v w : List A} {i j : ℕ}

def go (δ : A → X → X) (U : Finset X) (w : List A) : Finset X := U.image (run δ w)

@[simp] theorem go_nil (δ : A → X → X) (U : Finset X) : go δ U [] = U :=
  image_id

@[simp] theorem go_one (δ : A → X → X) (U : Finset X) (a : A) :
    go δ U [a] = U.image (δ a) := rfl

theorem go_append (δ : A → X → X) (U : Finset X) (v w : List A) :
    go δ U (v++w) = go δ (go δ U v) w := by
  simp only [go,run_cat,image_image]

theorem go_mono (δ : A → X → X) {U V : Finset X} (h : U ⊆ V) (w : List A) :
    go δ U w ⊆ go δ V w := image_subset_image h

theorem mem_go : x ∈ go δ U w ↔ ∃ y ∈ U, run δ w y = x := mem_image

theorem go_le (δ : A → X → X) (U : Finset X) (w : List A) :
    (go δ U w).card ≤ U.card := card_image_le

theorem go_inj (h : U.card ≤ (go δ U w).card) :
    Set.InjOn (run δ w) ↑U := injOn_of_card_image_eq (h.antisymm (go_le ..)).symm

theorem keep (h : U ⊆ V) (same : (go δ V w).card = V.card) :
    (go δ U w).card = U.card :=
  card_image_iff.mpr ((injOn_of_card_image_eq same).mono h)

theorem run_mem {u : X} (h : u ∈ U) (δ : A → X → X) (w : List A) :
    run δ w u ∈ go δ U w := mem_image_of_mem _ h

def Closed (δ : A → X → X) (U : Finset X) : Prop := ∀ a, U.image (δ a) ⊆ U

theorem Closed.words (h : Closed δ U) (w : List A) : go δ U w ⊆ U := by
  induction w with
  | nil => simp
  | cons a w ih =>
    change go δ U ([a]++w) ⊆ U
    rw [go_append,go_one]
    exact (go_mono δ (h a) w).trans ih

theorem Closed.run (h : Closed δ U) (w : List A) (hx : x ∈ U) :
    Cerny104.run δ w x ∈ U := h.words w (run_mem hx _ _)

variable [Fintype X]

def out (δ : A → X → X) (w : List A) : Finset X := go δ univ w

theorem go_sub (δ : A → X → X) (U : Finset X) (w : List A) :
    go δ U w ⊆ out δ w := go_mono δ (subset_univ _) _

theorem out_append (δ : A → X → X) (v w : List A) :
    out δ (v++w) = go δ (out δ v) w := go_append .. 

/-- Ball from all sources in U with the original word metric. -/
def ball (δ : A → X → X) (U : Finset X) (i : ℕ) : Finset X := by
  classical
  exact univ.filter (fun y ↦ ∃ w : List A, w.length ≤ i ∧ y ∈ go δ U w)

theorem mem_ball : x ∈ ball δ U i ↔ ∃ w : List A, w.length ≤ i ∧ x ∈ go δ U w := by
  classical
  simp [ball]

theorem sub_ball (δ : A → X → X) (U : Finset X) (i : ℕ) : U ⊆ ball δ U i :=
  fun _ hx ↦ mem_ball.mpr ⟨[],Nat.zero_le _,by simpa using hx⟩

@[simp] theorem ball_zero (δ : A → X → X) (U : Finset X) : ball δ U 0 = U := by
  ext
  simp [mem_ball]

theorem ball_le (h : i ≤ j) : ball δ U i ⊆ ball δ U j := by
  intro x hx
  obtain ⟨w,c,q⟩ := mem_ball.mp hx
  exact mem_ball.mpr ⟨w,c.trans h,q⟩

theorem ball_step (hx : x ∈ ball δ U i) (a : A) : δ a x ∈ ball δ U (i+1) := by
  obtain ⟨w,c,q⟩ := mem_ball.mp hx
  refine mem_ball.mpr ⟨w++[a],by simpa using c,?_⟩
  rw [go_append,go_one]
  exact mem_image_of_mem _ q

theorem ball_full (same : ball δ U (i+1) ⊆ ball δ U i) : Closed δ (ball δ U i) := by
  intro a x hx
  obtain ⟨y,q,rfl⟩ := mem_image.mp hx
  exact same (ball_step q a)

theorem ball_large (h : ¬ Closed δ (ball δ U i)) : U.card+i+1 ≤ (ball δ U (i+1)).card := by
  induction i with
  | zero =>
    have h' := card_lt_card (show ball δ U 0 ⊂ ball δ U (0+1) from
      ⟨ball_le (by omega),fun e ↦ h (ball_full e)⟩)
    simpa using (Nat.succ_le_of_lt h')
  | succ i ih =>
    have sm : ¬ Closed δ (ball δ U i) := by
      intro hi
      have eq : ball δ U (i+1) = ball δ U i := by
        refine Subset.antisymm ?_ (ball_le (by omega))
        intro x hx
        obtain ⟨w,_,m⟩ := mem_ball.mp hx
        exact hi.words w (go_mono δ (sub_ball δ U i) w m)
      exact h (eq.symm ▸ hi)
    have big := card_lt_card (show ball δ U (i+1) ⊂ ball δ U (i+1+1) from
      ⟨ball_le (by omega),fun e ↦ h (ball_full e)⟩)
    have := ih sm
    omega

theorem ball_growth (outside : ∃ w : List A, ¬ go δ U w ⊆ ball δ U i) :
    U.card+i ≤ (ball δ U i).card := by
  cases i with
  | zero => simp
  | succ j =>
    apply ball_large
    intro h
    obtain ⟨w,hout⟩ := outside
    exact hout (((go_mono δ (sub_ball δ U j) w).trans (h.words w)).trans (ball_le (by omega)))

theorem ball_point {y : X} : x ∈ ball δ {y} i ↔ ∃ w : List A, w.length ≤ i ∧ run δ w y = x := by
  simp [mem_ball,mem_go]

def forward (δ : A → X → X) (U : Finset X) : Finset X := by
  classical
  exact univ.filter (fun x ↦ ∃ w : List A, x ∈ go δ U w)

theorem mem_forward : x ∈ forward δ U ↔ ∃ w : List A, x ∈ go δ U w := by
  classical
  simp [forward]

theorem sub_forward (δ : A → X → X) (U : Finset X) : U ⊆ forward δ U :=
  fun _ hx ↦ mem_forward.mpr ⟨[],by simpa using hx⟩

theorem closed_forward (δ : A → X → X) (U : Finset X) : Closed δ (forward δ U) := by
  intro a x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨w,q⟩ := mem_forward.mp hy
  exact mem_forward.mpr ⟨w++[a],by rw [go_append,go_one]; exact mem_image_of_mem _ q⟩


theorem ball_stop (inc : ball δ U i ⊆ V) (small : V.card < U.card+i) :
    forward δ U ⊆ V := by
  intro z hz
  obtain ⟨w,q⟩ := mem_forward.mp hz
  by_contra miss
  have k := ball_growth (δ:=δ) (U:=U) (i:=i) ⟨w,fun l ↦ miss (inc (l q))⟩
  exact (not_le.mpr small) (k.trans (card_le_card inc))

variable {S : Finset X}

/-- All images from a set, without forgetting the actual costs. -/
def orb (δ : A → X → X) (S : Finset X) (i : ℕ) : Finset (Finset X) :=
  ball (fun a T ↦ T.image (δ a)) {S} i

omit [Fintype X] in
theorem run_sets (δ : A → X → X) (S : Finset X) (w : List A) :
    run (fun a T ↦ T.image (δ a)) w S = go δ S w := by
  induction w generalizing S with
  | nil => simp
  | cons a w ih =>
    rw [run_cons,ih]
    change go δ (go δ S [a]) w = go δ S ([a]++w)
    rw [go_append]

theorem mem_orb : U ∈ orb δ S i ↔ ∃ w : List A, w.length ≤ i ∧ go δ S w = U := by
  simp only [orb,ball_point,run_sets]

theorem orb_start (δ : A → X → X) (S : Finset X) (i : ℕ) : S ∈ orb δ S i :=
  mem_orb.mpr ⟨[],Nat.zero_le _,go_nil ..⟩

theorem orb_growth (kept : ∀ w : List A, w.length ≤ i → (go δ S w).card = S.card)
    (loss : ∃ w : List A, (go δ S w).card < S.card) : i+1 ≤ (orb δ S i).card := by
  obtain ⟨w,l⟩ := loss
  rw [Nat.add_comm,← card_singleton S]
  apply ball_growth
  refine ⟨w,fun bad ↦ ?_⟩
  have occurs : run (fun a T ↦ T.image (δ a)) w S ∈ orb δ S i :=
    bad (run_mem (mem_singleton_self _) _ _)
  rw [run_sets] at occurs
  obtain ⟨v,hv,e⟩ := mem_orb.mp occurs
  exact l.ne (e ▸ kept v hv)

theorem orb_step (h : U ∈ orb δ S i) (a : A) : U.image (δ a) ∈ orb δ S (i+1) :=
  ball_step h a

theorem orb_le (h : i ≤ j) : orb δ S i ⊆ orb δ S j := ball_le h

end Cerny105
