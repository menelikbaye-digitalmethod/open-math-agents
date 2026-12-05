import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1

/-! Restrict counterexamples by positive-degree support and single-vertex cut improvements. -/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H2_R2

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R2 (erase_total)
open OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1 (rootedSums)

lemma flipLoss {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (sym : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0)
    (b : V → Bool) (x : V) :
    let f := fun i => if i = x then !b i else b i
    let loss := fun c : V → Bool => ∑ i, ∑ j, if c i = c j then w i j else 0
    let same := ∑ j, if b x = b j then w x j else 0
    let opp := ∑ j, if b x ≠ b j then w x j else 0
    loss f + 2 * same = loss b + 2 * opp := by
  dsimp only
  let f : V → Bool := fun i => if i = x then !b i else b i
  let cost (c : V → Bool) (i j : V) := if c i = c j then w i j else 0
  let T := (univ : Finset V).erase x
  change (∑ i, ∑ j, cost f i j) + 2 * (∑ j, cost b x j) =
    (∑ i, ∑ j, cost b i j) + 2 * (∑ j, if b x ≠ b j then w x j else 0)
  have csym (c : V → Bool) (i j : V) : cost c i j = cost c j i := by
    by_cases h : c i = c j
    · simp [cost, h, sym i j]
    · simp [cost, h, Ne.symm h]
  have cd (c : V → Bool) : cost c x x = 0 := by simp [cost, diag]
  have part (c : V → Bool) := erase_total univ (mem_univ x) (cost c) (csym c) (cd c)
  have agree (i : V) (hi : i ∈ T) : f i = b i := if_neg (mem_erase.mp hi).1
  have core : (∑ i ∈ T, ∑ j ∈ T, cost f i j) = ∑ i ∈ T, ∑ j ∈ T, cost b i j := by
    apply sum_congr rfl; intro i hi
    apply sum_congr rfl; intro j hj
    simp only [cost, agree i hi, agree j hj]
  have row : (∑ j ∈ T, cost f x j) = ∑ j ∈ T, if b x ≠ b j then w x j else 0 := by
    apply sum_congr rfl; intro j hj
    have atx : f x = !b x := by simp [f]
    simp only [cost, atx, agree j hj]
    cases b x <;> cases b j <;> simp
  have full (c : V → Bool) : (∑ j ∈ T, cost c x j) = ∑ j, cost c x j := by
    simpa [T, cd] using sum_erase_add (univ : Finset V) (cost c x) (mem_univ x)
  have fullOpp : (∑ j ∈ T, if b x ≠ b j then w x j else 0) =
      ∑ j, if b x ≠ b j then w x j else 0 := by
    simpa [T] using sum_erase_add (univ : Finset V)
      (fun j => if b x ≠ b j then w x j else 0) (mem_univ x)
  rw [part f, part b]
  change (∑ i ∈ T, ∑ j ∈ T, cost f i j) + 2 * (∑ j ∈ T, cost f x j) + 2 * (∑ j, cost b x j) =
    (∑ i ∈ T, ∑ j ∈ T, cost b i j) + 2 * (∑ j ∈ T, cost b x j) + 2 * (∑ j, if b x ≠ b j then w x j else 0)
  rw [core, row, fullOpp, full b]
  omega

set_option maxHeartbeats 1000000 in
/-- A counterexample must survive every cut obtained by flipping one vertex
in the cut defined by the neighbourhood of an arbitrary root. -/
theorem counterexample_rooted_flip (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (fail : ∀ f : Fin 25 → Bool, 50 < ∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1:ℕ) else 0)
    (v x : Fin 25) (vx : ¬ G.Adj v x) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j, w i j
    let S := ∑ i, d i
    let C := ∑ j, w v j * w x j
    2 * (∑ j, w v j * d j) + 2 * d x + 51 ≤ S + 4 * C := by
  classical
  dsimp only
  let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
  let b (i : Fin 25) : Bool := decide (G.Adj v i)
  let f (i : Fin 25) : Bool := if i = x then !b i else b i
  let loss (c : Fin 25 → Bool) := ∑ i, ∑ j, if c i = c j then w i j else 0
  let C := ∑ j, w v j * w x j
  change 2 * (∑ j, w v j * ∑ k, w j k) + 2 * (∑ j,w x j) + 51 ≤ (∑ i,∑ j,w i j) + 4 * C
  have sym (i j : Fin 25) : w i j = w j i := by simp only [w, G.adj_comm i j]
  have diag (i : Fin 25) : w i i = 0 := by simp [w]
  have lt : 50 < loss f := by
    have h := fail f
    have eq (i j : Fin 25) : (if G.Adj i j ∧ f i = f j then (1:ℕ) else 0) =
        (if f i = f j then w i j else 0) := by by_cases e : f i = f j <;> simp [e, w]
    simpa only [eq, loss] using h
  have localEq (i j : Fin 25) : (if b i = b j then w i j else 0) + w v i*w i j + w v j*w i j = w i j := by
    by_cases ij : G.Adj i j <;> by_cases vi : G.Adj v i <;> by_cases vj : G.Adj v j <;>
      simp [w, b, ij, vi, vj]
    exact tri _ (is3Clique_triple_iff.mpr ⟨vi,vj,ij⟩)
  have total := sum_congr (s₁:=univ) rfl (fun i _ => sum_congr (s₁:=univ) rfl (fun j _ => localEq i j))
  simp only [sum_add_distrib] at total
  have root : loss b + 2 * (∑ j, w v j * ∑ k, w j k) = ∑ i, ∑ j, w i j := by
    change loss b + (∑ i, ∑ j, w v i * w i j) + (∑ i, ∑ j, w v j * w i j) = _ at total
    have both := rootedSums w sym v
    rw [← both, ← Nat.add_assoc]
    exact total
  have opp : (∑ j, if b x ≠ b j then w x j else 0) = C := by
    apply sum_congr rfl; intro j _
    by_cases hj : G.Adj v j <;> simp [b, w, vx, hj]
  have sumRow : (∑ j, if b x = b j then w x j else 0) + C = ∑ j, w x j := by
    rw [← opp, ← sum_add_distrib]
    apply sum_congr rfl; intro j _
    by_cases h : b x = b j <;> simp [h]
  have flip := flipLoss w sym diag b x
  change loss f + 2*(∑ j, if b x = b j then w x j else 0) =
    loss b + 2*(∑ j, if b x ≠ b j then w x j else 0) at flip
  rw [opp] at flip
  omega

set_option maxHeartbeats 1000000 in
/-- Restrict both averaging steps to vertices of positive degree. -/
lemma support_cap (w : Fin 25 → Fin 25 → ℕ) (sym : ∀ i j, w i j = w j i) :
    let d (i : Fin 25) := ∑ j, w i j
    let S := ∑ i, d i
    let A := univ.filter (fun i => 0 < d i)
    200 ≤ S → (∀ v, 2 * (∑ j, w v j * d j) + 51 ≤ S) →
    24 ≤ A.card ∧ (222 ≤ S → 25 ≤ A.card) := by
  dsimp only
  let d (i : Fin 25) := ∑ j, w i j
  let S := ∑ i, d i
  let A := univ.filter (fun i => 0 < d i)
  let p (i : Fin 25) := ∑ j, w i j * d j
  change 200 ≤ S → (∀ v, 2 * p v + 51 ≤ S) → 24 ≤ A.card ∧ (222 ≤ S → 25 ≤ A.card)
  intro low cap
  have drop (f : Fin 25 → ℕ) (hf : ∀ i, d i = 0 → f i = 0) :
      (∑ i ∈ A, f i) = ∑ i, f i := by
    dsimp only [A]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : 0 < d i
    · simp [h]
    · simp [h, hf i (by omega)]
  have dp (i : Fin 25) (hi : d i = 0) : p i = 0 := by
    apply sum_eq_zero
    intro j hj
    have h := single_le_sum (f := w i) (fun k (_ : k ∈ univ) => Nat.zero_le (w i k)) hj
    change w i j ≤ d i at h
    have z : w i j = 0 := by omega
    simp [z]
  have swap : (∑ i, p i) = ∑ i, d i ^ 2 := by
    dsimp only [p]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul]
    have col : (∑ i, w i j) = d j := sum_congr rfl (fun i _ => sym i j)
    rw [col, pow_two]
  have fullS : (∑ i ∈ A, d i) = S := drop d (fun _ h => h)
  have fullSq : (∑ i ∈ A, d i ^ 2) = ∑ i, p i := by
    rw [drop _ (fun i h => by simp [h]), swap]
  have cs := sq_sum_le_card_mul_sum_sq (s := A) (f := d)
  rw [fullS, fullSq, ← drop p dp] at cs
  change S ^ 2 ≤ A.card * (∑ i ∈ A, p i) at cs
  have bnd : ∀ k : ℕ, A.card ≤ k → 2 * S ^ 2 + k^2 * 51 ≤ k^2 * S := by
    intro k hk
    have point (i : Fin 25) (_ : i ∈ A) : 2 * p i ≤ S - 51 := by have := cap i; omega
    have q := sum_le_sum point
    simp only [← mul_sum, sum_const, nsmul_eq_mul] at q
    change 2 * (∑ i ∈ A, p i) ≤ A.card * (S - 51) at q
    have q' := Nat.mul_le_mul_left A.card q
    have cs' := Nat.mul_le_mul_left 2 cs
    have mono := Nat.mul_le_mul (Nat.mul_le_mul hk hk) (Nat.le_refl (S-51))
    have t : 2 * S^2 ≤ k^2 * (S-51) := by
      calc
        _ ≤ A.card * (2 * ∑ i ∈ A, p i) := by simpa only [Nat.mul_left_comm, Nat.mul_assoc] using cs'
        _ ≤ A.card * A.card * (S-51) := by simpa only [Nat.mul_assoc] using q'
        _ ≤ _ := by simpa only [pow_two] using mono
    have hs : S - 51 + 51 = S := by omega
    calc
      _ ≤ k^2 * (S-51) + k^2 * 51 := Nat.add_le_add_right t _
      _ = _ := by rw [← Nat.mul_add, hs]
  constructor
  · by_contra! h
    have z := bnd 23 (by omega)
    norm_num at z
    nlinarith [Nat.zero_le ((S-200)^2), Nat.sub_add_cancel low]
  · intro high
    by_contra! h
    have z := bnd 24 (by omega)
    norm_num at z
    nlinarith [Nat.zero_le ((S-222)^2), Nat.sub_add_cancel high]

/-- The residual case with an isolated vertex. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j, w i j
    let S := ∑ i, d i
    200 ≤ S → S ≤ 248 →
    S ≤ 221 →
    (Finset.univ.filter (fun i => 0 < d i)).card = 24 →
    (∀ v x, ¬ G.Adj v x →
      2 * (∑ j, w v j * d j) + 2 * d x + 51 ≤ S + 4 * (∑ j, w v j * w x j)) →
    (¬ ∃ g : Fin 25 → Fin 5, ∀ i j, G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    (∀ v, 2*(∑ j, w v j*d j)+51 ≤ S) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
    ∀ a b c d e : Fin 25, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
    (∃ u, ¬G.Adj u a ∧ ¬G.Adj u b ∧ ¬G.Adj u c ∧ ¬G.Adj u d ∧ ¬G.Adj u e) →
    ∃ f : Fin 25 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0) ≤ (50:ℕ)

/-- The residual case with no isolated vertex. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j, w i j
    let S := ∑ i, d i
    200 ≤ S → S ≤ 248 →
    (Finset.univ.filter (fun i => 0 < d i)).card = 25 →
    (∀ v x, ¬ G.Adj v x →
      2 * (∑ j, w v j * d j) + 2 * d x + 51 ≤ S + 4 * (∑ j, w v j * w x j)) →
    (¬ ∃ g : Fin 25 → Fin 5, ∀ i j, G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    (∀ v, 2*(∑ j, w v j*d j)+51 ≤ S) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
    ∀ a b c d e : Fin 25, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
    (∃ u, ¬G.Adj u a ∧ ¬G.Adj u b ∧ ¬G.Adj u c ∧ ¬G.Adj u d ∧ ¬G.Adj u e) →
    ∃ f : Fin 25 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0) ≤ (50:ℕ)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1.H2 := by
  classical
  unfold H1 H2 OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1.H2
  intro lower upper G tri
  dsimp only
  intro low high noC root induced a b c d e ab bc cd de ea out
  by_contra! fail
  have stable := counterexample_rooted_flip G tri fail
  have cut : ∃ f : Fin 25 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0) ≤ (50:ℕ) := by
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    have sym (i j : Fin 25) : w i j = w j i := by simp only [w, G.adj_comm i j]
    let S := ∑ i, ∑ j, w i j
    let A := univ.filter (fun i => 0 < ∑ j, w i j)
    have bounds : 24 ≤ A.card ∧ (222 ≤ S → 25 ≤ A.card) := support_cap w sym low root
    have atMost : A.card ≤ 25 := by
      simpa using (card_le_card (filter_subset (fun i => 0 < ∑ j, w i j) univ))
    by_cases full : A.card = 25
    · exact upper G tri low high full stable noC root induced a b c d e ab bc cd de ea out
    · have support : A.card = 24 := by omega
      have few : S ≤ 221 := by
        by_contra! h
        have := bounds.2 (by omega)
        omega
      exact lower G tri low high few support stable noC root induced a b c d e ab bc cd de ea out
  obtain ⟨f, hf⟩ := cut
  exact (not_lt_of_ge hf) (fail f)

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H2_R2
