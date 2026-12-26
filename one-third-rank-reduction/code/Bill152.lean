/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Groups152

/-!
# The price and the support size of one time coordinate
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

universe uQ
variable {Q : Type uQ} {G : ℕ → Finset Q → Prop} {H : Finset Q → Prop}
    {X Y Z R C : Finset Q} {x : Q} {I : Finset (Finset Q)}
    {E : ℕ → Finset Q → Q → ℝ} {T U V : Finset ℕ} {n m k s t W : ℕ}

variable [Fintype Q] [DecidableEq Q] {A : Type*} {δ : A → Q → Q} {a : A}
    {p : Q → Q} {S : Finset Q} {l : List ℕ} {K D : ℕ}

def rows (p : Q → Q) (l : List ℕ) (t : ℕ) (C : Finset Q) := phase p t (waves p l C)

def packet (p : Q → Q) (I : Finset (Finset Q)) (l : List ℕ) (t : ℕ) :=
  I.biUnion (fun C ↦ sheets p C l t)

theorem packet_size (p : Q → Q) (I : Finset (Finset Q)) (l : List ℕ) (t : ℕ) :
    (packet p I l t).card ≤ I.card * 2^l.length :=
  card_biUnion_le_card_mul _ _ _ (fun _ _ ↦ sheets_card ..)

theorem packet_seen (ok : ∀ C ∈ I, Seen δ S n C) (b : n+t+l.sum ≤ D)
    (m : C ∈ packet (δ a) I l t) : Seen δ S D C := by
  obtain ⟨E,c,w⟩ := mem_biUnion.mp m
  exact seen_sheets (ok E c) w b

theorem time_price (g : Game (Seen δ S D) G) (a : A)
    (ok : ∀ C ∈ I, Seen δ S n C) (b : ∀ t ∈ T, n+t+l.sum ≤ D)
    (ne : l ≠ []) (lim : I.card * 2^l.length ≤ W) :
    CanCharge (Seen δ S D) G I (rows (δ a) l) T W := by
  intro t h m R c
  have cost := (packet_size (δ a) I l t).trans lim
  obtain ⟨Y,y,s,f⟩ := g.complete (g.down (Nat.add_le_add_left cost m) c)
    (fun _ z ↦ packet_seen ok (b t h) z)
  refine ⟨Y,y,s,?_⟩
  intro Z z i j C u
  obtain rfl := mem_singleton.mp j
  rw [show (0:ℝ) = if l = [] then 1 else 0 by simp [ne]]
  exact sheets_sum (fun _ v ↦ f _ (mem_biUnion.mpr ⟨C,u,v⟩) z)

open scoped Classical in
theorem time_size (a : A)
    (ok : ∀ C ∈ I, Seen δ S n C) (b : n+t+l.sum ≤ D)
    (s : Sparse (Seen δ S D) R K) (lim : I.card * 2^l.length ≤ W) :
    (R.filter (Occurs I (rows (δ a) l) t)).card ≤ W*K := by
  classical
  let J := packet (δ a) I l t
  let part (C : Finset Q) := R.filter (fun x ↦ x ∈ C)
  have sub : R.filter (Occurs I (rows (δ a) l) t) ⊆ J.biUnion part := by
    intro x m
    obtain ⟨r,C,c,w⟩ := mem_filter.mp m
    obtain ⟨E,u,d⟩ := sheets_cover w
    exact mem_biUnion.mpr ⟨E,mem_biUnion.mpr ⟨C,c,u⟩,mem_filter.mpr ⟨r,d⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul J part K
    (fun _ m ↦ s (packet_seen ok b m))).trans
      (Nat.mul_le_mul_right K ((packet_size ..).trans lim)))

omit [Fintype Q] [DecidableEq Q] in
theorem solved_orthogonal {E' : Finset Q → Q → ℝ} {f : Q → ℝ} (h : f ∈ grid p I E' n)
    (u : Solves I (fun t C ↦ phase p t (E' C)) (range (n+1)) Z) :
    ∑ x ∈ Z, f x = 0 := by
  unfold grid at h
  induction h using Submodule.span_induction with
  | mem f m =>
    obtain ⟨C,c,t,b,rfl⟩ := m
    exact u t (mem_range.mpr (Nat.lt_succ_of_le b)) C c
  | zero => simp
  | add f g _ _ hf hg => simp only [Pi.add_apply,sum_add_distrib,hf,hg,add_zero]
  | smul c f _ hf => simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hf,mul_zero]

#print axioms time_price
#print axioms time_size

end Cerny152
