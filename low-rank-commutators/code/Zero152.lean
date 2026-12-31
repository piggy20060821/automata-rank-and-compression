/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Costs152

/-!
# Excluding a positive kernel by solving the charged system
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}

theorem feasible (g : Game (Seen δ S (5*n)) 𝒢)
    (nn : Fintype.card Q ≤ n) (pos : 0 < n) (pl : 0 < L) (pq : 0 < q)
    (many : n ≤ m*L) (dA : (holes δ a).card ≤ d)
    (ok : ∀ C ∈ I, Seen δ S n C) (dI : I.card ≤ d)
    (s : Sparse (Seen δ S (5*n)) R K) (h : 𝒢 (price n d K L q m) R)
    (w : x ∈ R) :
    ∃ Z, x ∈ Z ∧ Solves I (rows (δ a) (factors (δ a) I R L)) (range (n+1)) Z := by
  let P := marked (δ a) R I (holes δ a) n m L
  have size : P.card ≤ (1+d)*m := marked_size _ _ _ nn many pl dA
  obtain ⟨X,j,t,u,y⟩ := g.fix h x
  obtain ⟨Y,c,e,z⟩ := g.fix_all (g.down (Nat.add_le_add_left size (charge n d K L q)) j)
  have f := gap_rule nn (e.trans t) z
  have b := gaps_size (area a L nn pos ok dI s) many pos dA
  have c' : 𝒢 ((chunk q (steps d K L) + (range (n+1)).card/q)*width d K L) Y := by
    rw [card_range]
    exact c
  obtain ⟨Z,r,m⟩ := separate g pq b (run_charge g a L nn pos ok dI s) c' f
  exact ⟨Z,(r.up e (g.hits c)).2 x (y.mpr w) u,m⟩

theorem kills (g : Game (Seen δ S (5*n)) 𝒢)
    (nn : Fintype.card Q ≤ n) (pos : 0 < n) (pl : 0 < L) (pq : 0 < q)
    (many : n ≤ m*L) (dA : (holes δ a).card ≤ d)
    (s : Sparse (Seen δ S (5*n)) R K) (h : 𝒢 (price n d K L q m) R)
    (w : x ∈ R) (m₀ : f ∈ zone δ S) (a₀ : Away δ a f) (p : 0 ≤ f) :
    f x = 0 := by
  obtain ⟨I,dI,ok,gen⟩ := directions δ S a
  have u (C : Finset Q) (c : C ∈ I) : Seen δ S n C := by
    obtain ⟨u,r,e⟩ := ok C c
    exact ⟨u,r.trans nn,e⟩
  obtain ⟨Z,y,t⟩ := feasible g nn pos pl pq many dA u (dI.trans dA) s h w
  have ort := solved_orthogonal
    (grid_lift (L:=factors (δ a) I R L) gen ok (fun _ m ↦ factors_pos _ m) nn m₀ a₀) t
  have b : f x ≤ ∑ i ∈ Z, f i := single_le_sum (f:=f) (fun i _ ↦ p i) y
  exact le_antisymm (b.trans_eq ort) (p x)

#print axioms kills

end Cerny152
