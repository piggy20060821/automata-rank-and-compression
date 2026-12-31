/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import EditedLetters
public import Mathlib.Data.ZMod.Basic

/-!
# A two-letter action obtained by changing one edge of the discrete torus

Here false moves horizontally, except that it skips a point at the origin.
The letter true moves vertically. The row label is shifted by a constant.
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110

namespace Grid

abbrev Point (m : ℕ) := ZMod m × ZMod m

def move (m : ℕ) (a : Bool) : Point m :=
  if a then (0, 1) else (1, 0)

def plain (m : ℕ) (a : Bool) (x : Point m) := x + move m a

def step (m : ℕ) (a : Bool) (x : Point m) : Point m :=
  if a = false ∧ x = 0 then (2,0) else plain m a x

variable {m : ℕ}

theorem clean (m : ℕ) (c a : Bool) (x : Point m) :
    plain m a (plain m c x) = plain m c (plain m a x) := by
  exact add_right_comm _ _ _

theorem edits (m : ℕ) [NeZero m] (a : Bool) :
    (univ.filter fun x ↦ step m a x ≠ plain m a x).card ≤ 1 := by
  apply (card_le_card (t:={(0 : Point m)}) ?_).trans (card_singleton _).le
  intro x hx
  have bad := (mem_filter.mp hx).2
  by_contra miss
  have nz : x ≠ 0 := by simpa using miss
  exact bad (by simp [step, nz])

theorem horizontal (i j : ZMod m) (h : (i,j) ≠ (0 : Point m)) :
    step m false (i,j) = (i+1,j) := by
  simp [step, h, plain, move, Prod.mk_add_mk]

theorem vertical (i j : ZMod m) : step m true (i,j) = (i,j+1) := by
  simp [step, plain, move, Prod.mk_add_mk]

theorem shift_v (i j : ZMod m) (t : ℕ) :
    run (step m) (List.replicate t true) (i,j) = (i,j+t) := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ, run_cons, vertical, ih, Nat.cast_succ]
    congr 1
    abel

theorem shift_h (i j : ZMod m) (hj : j ≠ 0) (t : ℕ) :
    run (step m) (List.replicate t false) (i,j) = (i+t,j) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    have h : (i,j) ≠ (0 : Point m) := fun h ↦ hj (congrArg Prod.snd h)
    rw [List.replicate_succ, run_cons, horizontal _ _ h, ih, Nat.cast_succ]
    congr 1
    abel

variable [NeZero m] [Fact (1 < m)]

def fromRow (j k s : ZMod m) :=
  List.replicate (1-j).val true ++ List.replicate s.val false ++ List.replicate (k-1).val true

theorem translate (i j k s : ZMod m) :
    run (step m) (fromRow j k s) (i,j) = (i+s,k) := by
  simp only [fromRow, run_cat, Function.comp_apply, shift_v, ZMod.natCast_zmod_val,
    add_sub_cancel]
  rw [shift_h _ _ one_ne_zero, shift_v, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    add_sub_cancel]

theorem connected (m : ℕ) [NeZero m] [Fact (1 < m)] : TransitiveAction (step m) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact ⟨fromRow j l (k-i), by rw [translate, add_sub_cancel]⟩

theorem singular (m : ℕ) [Fact (1 < m)] : ¬ Function.Injective (step m false) := by
  intro hi
  have h : ((1,0) : Point m) ≠ 0 := fun eq ↦ one_ne_zero (congrArg Prod.fst eq)
  apply h
  apply hi
  rw [horizontal _ _ h]
  simp [step, one_add_one_eq_two]

omit [NeZero m] in
theorem permutation_word (w : List Bool) (h : ∀ a ∈ w, Function.Bijective (step m a))
    (x : Point m) : (run (step m) w x).1 = x.1 := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [run_cons, ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))]
    cases a with
    | false => exact (singular m (h false (by simp)).1).elim
    | true => obtain ⟨i,j⟩ := x; rw [vertical]

theorem merge_n (t : ℕ) (i j : ZMod m) :
    ∃ w, run (step m) w (i,j) = run (step m) w (i+t,j) := by
  induction t generalizing i j with
  | zero => exact ⟨[], by simp⟩
  | succ t ih =>
    by_cases ht : ((t+1 : ℕ) : ZMod m) = 0
    · exact ⟨[], by rw [ht, add_zero]⟩
    obtain ⟨w, hw⟩ := ih 2 0
    refine ⟨fromRow j 0 (-i) ++ false :: w, ?_⟩
    have hx : (((t+1 : ℕ) : ZMod m), (0:ZMod m)) ≠ (0 : Point m) :=
      fun e ↦ ht (congrArg Prod.fst e)
    have jump : step m false (0,0) = (2,0) := by simp [step]
    simp only [run_cat, Function.comp_apply, translate, add_neg_cancel, run_cons,
      show i + ((t+1 : ℕ) : ZMod m) + -i = ((t+1 : ℕ) : ZMod m) by abel,
      jump, horizontal _ _ hx]
    rw [show ((t+1 : ℕ) : ZMod m) + 1 = 2 + (t:ZMod m) by
      rw [Nat.cast_succ, ← one_add_one_eq_two]; abel]
    exact hw

theorem same_row (x y : Point m) (eq : x.2 = y.2) :
    ∃ w, run (step m) w x = run (step m) w y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  change j = l at eq
  subst l
  simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using merge_n (k-i).val i j

omit [Fact (1 < m)] [NeZero m] in
theorem row_change (x : Point m) (a : Bool) :
    (step m a x).2 = x.2 + (move m a).2 := by
  by_cases h : a = false ∧ x = 0
  · rcases h with ⟨rfl, rfl⟩
    simp [step, move]
  rw [step, ite_eq_right h]
  rfl

omit [Fact (1 < m)] [NeZero m] in
theorem row_eq (w : List Bool) (x y : Point m) :
    (run (step m) w x).2 = (run (step m) w y).2 ↔ x.2 = y.2 := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
    rw [run_cons, run_cons, ih, row_change, row_change, add_left_inj]

theorem min_card (w : List Bool)
    (minim : ∀ v, (out (step m) w).card ≤ (out (step m) v).card) :
    (out (step m) w).card = m := by
  apply le_antisymm
  · have inj : Set.InjOn Prod.snd (↑(out (step m) w) : Set (Point m)) := by
      intro x hx y hy eq
      obtain ⟨v,hv⟩ := same_row x y eq
      have card := minim (w ++ v)
      rw [out_append, go] at card
      exact (card_image_iff.mp (le_antisymm card_image_le card)) hx hy hv
    have upper := card_le_univ ((out (step m) w).image Prod.snd)
    rw [card_image_iff.mpr inj, ZMod.card] at upper
    exact upper
  · let f := fun j : ZMod m ↦ run (step m) w (0,j)
    have incl : Set.MapsTo f (↑(univ : Finset (ZMod m))) ↑(out (step m) w) :=
      fun j _ ↦ run_mem (mem_univ _) (step m) w
    have inj : Set.InjOn f (↑(univ : Finset (ZMod m))) := by
      intro i _ j _ h
      exact (row_eq w (0,i) (0,j)).mp (congrArg Prod.snd h)
    simpa only [card_univ, ZMod.card] using card_le_card_of_injOn f incl inj

theorem minimum_rank (m : ℕ) [NeZero m] [Fact (1 < m)] :
    ∃ w, (out (step m) w).card = m ∧ ∀ v, m ≤ (out (step m) v).card := by
  classical
  have any : ∃ r : ℕ, ∃ w : List Bool, (out (step m) w).card = r := ⟨_, [], rfl⟩
  obtain ⟨w, hw⟩ := Nat.find_spec any
  have opt (v) : (out (step m) w).card ≤ (out (step m) v).card :=
    hw.le.trans (Nat.find_min' any ⟨v,rfl⟩)
  exact ⟨w, min_card w opt, fun v ↦ (min_card w opt).ge.trans (opt v)⟩

omit [Fact (1 < m)] [NeZero m] in
theorem drift (m : ℕ) (w : List Bool) :
    ∃ r : Point m, ∀ x, run (plain m) w x = x + r := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons a w ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨move m a + r, fun x ↦ by rw [run_cons, hr, plain, add_assoc]⟩

omit [Fact (1 < m)] [NeZero m] in
theorem exceptions (m : ℕ) (w : List Bool) :
    ∃ E : Finset (Point m), E.card ≤ w.length ∧
      ∀ x ∉ E, run (step m) w x = run (plain m) w x := by
  induction w with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons a w ih =>
    obtain ⟨E, he, eq⟩ := ih
    let D := E.image fun y ↦ y - move m a
    refine ⟨insert 0 D, ?_, ?_⟩
    · exact (card_insert_le _ _).trans
        (Nat.add_le_add_right (card_image_le.trans he) 1)
    intro x hx
    have h : x ≠ 0 ∧ x ∉ D := by simpa using hx
    have miss : plain m a x ∉ E := fun hE ↦
      h.2 (mem_image.mpr ⟨_,hE,add_sub_cancel_right _ _⟩)
    have agree : step m a x = plain m a x := by simp [step, h.1]
    rw [run_cons, run_cons, agree, eq _ miss]

def repeatWord (w : List Bool) : ℕ → List Bool
  | 0 => []
  | t+1 => w ++ repeatWord w t

theorem repeat_length (w : List Bool) (t : ℕ) :
    (repeatWord w t).length = t*w.length := by
  induction t with
  | zero => simp [repeatWord]
  | succ t ih => rw [repeatWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

omit [Fact (1 < m)] [NeZero m] in
theorem repeat_run (f : Bool → Point m → Point m) (w : List Bool) (t : ℕ) :
    run f (repeatWord w t) = (run f w)^[t] := by
  induction t with
  | zero => rfl
  | succ t ih => rw [repeatWord, run_cat, ih, Function.iterate_succ]

omit [Fact (1 < m)] [NeZero m] in
theorem period (m : ℕ) (w : List Bool) (x : Point m) :
    run (plain m) (repeatWord w m) x = x := by
  obtain ⟨⟨i,j⟩, dr⟩ := drift m w
  have aux (t : ℕ) : run (plain m) (repeatWord w t) x =
      x + ((t:ZMod m)*i, (t:ZMod m)*j) := by
    induction t generalizing x with
    | zero => simp [repeatWord, show ((0,0) : Point m) = 0 from rfl]
    | succ t ih =>
      rw [repeatWord, run_cat, Function.comp_apply, ih, dr, add_assoc, Nat.cast_succ,
        add_mul, add_mul, one_mul, one_mul]
      exact congrArg (fun y ↦ x + y) (Prod.ext (add_comm i _) (add_comm j _))
  rw [aux, ZMod.natCast_self, zero_mul, zero_mul, show ((0,0) : Point m) = 0 from rfl, add_zero]

/-- Every cycle contributing a fixed point of the m-th iterate has size at most m. -/
theorem many_periodic (m : ℕ) [NeZero m] (w : List Bool) :
    m * (m - w.length) ≤ (univ.filter fun x ↦ (run (step m) w)^[m] x = x).card := by
  obtain ⟨E, small, agree⟩ := exceptions m (repeatWord w m)
  rw [repeat_length] at small
  have sub : univ \ E ⊆ (univ.filter fun x ↦ (run (step m) w)^[m] x = x) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← repeat_run, agree _ (mem_sdiff.mp hx).2, period]
  apply le_trans _ (card_le_card sub)
  rw [card_sdiff, inter_univ, card_univ, Nat.mul_sub, show Fintype.card (Point m) = m*m by
    unfold Point
    rw [Fintype.card_prod, ZMod.card]]
  exact Nat.sub_le_sub_left small _

theorem cycle_cover (m : ℕ) [NeZero m] (w : List Bool) (C : Finset (Point m))
    (covers : ∀ x, (run (step m) w)^[m] x = x →
      ∃ y ∈ C, ∃ j < m, (run (step m) w)^[j] y = x) :
    m - w.length ≤ C.card := by
  let g := fun t : ℕ × Point m ↦ (run (step m) w)^[t.1] t.2
  let all := (range m) ×ˢ C
  have sub : (univ.filter fun x ↦ (run (step m) w)^[m] x = x) ⊆ all.image g := by
    intro x hx
    obtain ⟨y, hy, j, hj, eq⟩ := covers x (mem_filter.mp hx).2
    exact mem_image.mpr ⟨(j,y),mem_product.mpr ⟨mem_range.mpr hj,hy⟩, eq⟩
  have lower := (many_periodic m w).trans ((card_le_card sub).trans card_image_le)
  unfold all at lower
  rw [card_product, card_range] at lower
  exact Nat.le_of_mul_le_mul_left lower (NeZero.pos m)

open Cerny187.Low Edits

theorem bracket (m : ℕ) [NeZero m] (c a : Bool) :
    gap ((pull (step m) [c]).comp (pull (step m) [a]))
      ((pull (step m) [a]).comp (pull (step m) [c])) ≤ 2 := by
  let F := fun u ↦ pull (step m) [u]
  let B := fun u ↦ pull (plain m) [u]
  have tr : F true = B true := by
    apply LinearMap.ext
    intro f
    funext x
    exact congrArg f (show step m true x = plain m true x by simp [step])
  have ok : gap (F false) (B false) ≤ 1 := few_changes false (edits m false)
  have zero (f : Op (Point m)) : gap f f = 0 := by simp [gap]
  have lr : gap ((F false).comp (F true)) ((F true).comp (F false)) ≤ 2 := by
    have eq : (B false).comp (B true) = (B true).comp (B false) := by
      apply LinearMap.ext
      intro f
      funext x
      exact congrArg f (clean m false true x)
    rw [tr]
    apply (triangle _ ((B false).comp (B true)) _).trans
    have l := pair (F false) (B true) (B false) (B true)
    have r := pair (B true) (F false) (B true) (B false)
    rw [zero] at l
    rw [zero, ← eq, reversed] at r
    omega
  change gap ((F c).comp (F a)) ((F a).comp (F c)) ≤ 2
  cases c <;> cases a
  · rw [zero]; decide
  · exact lr
  · rw [reversed]; exact lr
  · rw [zero]; decide

#print axioms bracket
#print axioms cycle_cover
#print axioms edits
#print axioms connected
#print axioms permutation_word
#print axioms minimum_rank
#print axioms many_periodic

end Grid

end Cerny188
