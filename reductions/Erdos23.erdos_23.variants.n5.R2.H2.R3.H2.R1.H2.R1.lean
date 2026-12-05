import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1

/-!
A counterexample extends to a maximal triangle-free graph. Coloring a
neighborhood against its complement bounds the sum of the neighbor degrees at
each vertex. Summing over the roots bounds the degree squares. Two adjacent
roots have disjoint neighborhoods. Their joint degree constraint rules out a
degree-eleven vertex when at most nine vertices have degree seven.

The neighborhood-cut identity adapts the order-25 argument in the merged
reduction Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R3.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical BigOperators

private lemma neighborhood_cut (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3) (v : Fin 22) :
    let c (i : Fin 22) := decide (K.Adj v i)
    (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
      2 * (∑ i ∈ K.neighborFinset v, K.degree i) = 2 * K.edgeFinset.card := by
  intro c
  let w (i j : Fin 22) := if K.Adj i j then (1 : ℕ) else 0
  let P := ∑ i ∈ K.neighborFinset v, K.degree i
  have sym (i j : Fin 22) : w i j = w j i := by simp only [w, K.adj_comm i j]
  have row (i : Fin 22) : (∑ j, w i j) = K.degree i := by
    rw [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter, card_filter]
  have first : (∑ i, ∑ j, w v i * w i j) = P := by
    simp_rw [← mul_sum, row]
    simp only [P, w, K.neighborFinset_eq_filter, sum_filter, ite_mul, one_mul, zero_mul]
  have second : (∑ i, ∑ j, w v j * w i j) = P := by
    rw [sum_comm, ← first]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [sym j i]))
  have edge (i j : Fin 22) :
      (if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        w v i * w i j + w v j * w i j = w i j := by
    by_cases h : K.Adj i j <;> by_cases a : K.Adj v i <;> by_cases b : K.Adj v j <;>
      simp [w, c, h, a, b]
    exact (tri _ (is3Clique_triple_iff.mpr ⟨a, b, h⟩)).elim
  have total := sum_congr (s₁ := univ) rfl
    (fun i _ => sum_congr (s₁ := univ) rfl (fun j _ => edge i j))
  simp only [sum_add_distrib, first, second, row, K.sum_degrees_eq_twice_card_edges] at total
  change _ + 2 * P = _
  omega

private lemma square_sum (K : SimpleGraph (Fin 22)) :
    (∑ v, ∑ i ∈ K.neighborFinset v, K.degree i) = ∑ i, K.degree i ^ 2 := by
  simp_rw [K.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have term (v : Fin 22) : (if K.Adj v i then K.degree i else 0) =
      (if K.Adj i v then (1 : ℕ) else 0) * K.degree i := by
    rw [K.adj_comm v i]
    by_cases h : K.Adj i v <;> simp [h]
  simp_rw [term, ← sum_mul, ← card_filter, ← K.neighborFinset_eq_filter,
    K.card_neighborFinset_eq_degree, pow_two]

private lemma square_lower (d b : ℕ) : (2 * b + 1) * d ≤ d ^ 2 + b * (b + 1) := by
  have h : (2 * (b : ℤ) + 1) * (d : ℤ) ≤ (d : ℤ) ^ 2 + (b : ℤ) * ((b : ℤ) + 1) := by
    by_cases small : (d : ℤ) ≤ b
    · nlinarith [mul_nonneg (show 0 ≤ (b : ℤ) - d by omega)
        (show 0 ≤ (b : ℤ) + 1 - d by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ (d : ℤ) - b by omega)
        (show 0 ≤ (d : ℤ) - b - 1 by omega)]
  exact_mod_cast h

private lemma square_cap (K : SimpleGraph (Fin 22))
    (rootCap : ∀ v, (∑ i ∈ K.neighborFinset v, K.degree i) + 17 ≤ K.edgeFinset.card) :
    (∑ i, K.degree i ^ 2) + 374 ≤ 22 * K.edgeFinset.card := by
  have h := sum_le_sum (s := univ) (fun v _ => rootCap v)
  simpa only [sum_add_distrib, square_sum, sum_const, card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul, Nat.reduceMul] using h

private lemma edge_cap (K : SimpleGraph (Fin 22))
    (cap : (∑ i, K.degree i ^ 2) + 374 ≤ 22 * K.edgeFinset.card) :
    K.edgeFinset.card ≤ 100 := by
  have h := sum_le_sum (s := univ) (fun i _ => square_lower (K.degree i) 9)
  simp only [sum_add_distrib, ← mul_sum, K.sum_degrees_eq_twice_card_edges, sum_const,
    card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.reduceMul, Nat.reduceAdd] at h
  omega

private lemma degree_floor (K : SimpleGraph (Fin 22)) (lower : ∀ i, 7 ≤ K.degree i)
    (few : (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9) (W : Finset (Fin 22)) :
    8 * W.card ≤ (∑ i ∈ W, K.degree i) + (W.filter (fun i => K.degree i ≤ 7)).card ∧
    (W.filter (fun i => K.degree i ≤ 7)).card ≤ 9 := by
  have point (i : Fin 22) : 8 ≤ K.degree i + if K.degree i ≤ 7 then 1 else 0 := by
    split <;> have := lower i <;> omega
  have h := sum_le_sum (s := W) (fun i _ => point i)
  refine ⟨?_, (card_le_card (fun i hi => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hi).2⟩)).trans few⟩
  simpa only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_comm W.card, ← card_filter] using h

/-- Adjacent roots have disjoint neighborhoods. If they cover at least
nineteen vertices, the remaining degree sum is at most thirty-three. -/
private lemma adjacent_degree_cap (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    (upper : ∀ i, K.degree i ≤ 11)
    (rootCap : ∀ v, (∑ i ∈ K.neighborFinset v, K.degree i) + 17 ≤ K.edgeFinset.card)
    {u v : Fin 22} (uv : K.Adj u v) :
    K.degree u + K.degree v ≤ 18 := by
  let W := K.neighborFinset u ∪ K.neighborFinset v
  have disj : Disjoint (K.neighborFinset u) (K.neighborFinset v) := by
    apply Finset.disjoint_left.mpr
    intro i ui vi
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨uv, (K.mem_neighborFinset u i).mp ui, (K.mem_neighborFinset v i).mp vi⟩)
  have cardW : W.card = K.degree u + K.degree v := by
    simp only [W, card_union_of_disjoint disj, K.card_neighborFinset_eq_degree]
  have degreeSum := sum_add_sum_compl W (fun i => K.degree i)
  rw [K.sum_degrees_eq_twice_card_edges] at degreeSum
  change (∑ i ∈ K.neighborFinset u ∪ K.neighborFinset v, K.degree i) +
    (∑ i ∈ Wᶜ, K.degree i) = _ at degreeSum
  rw [sum_union disj] at degreeSum
  have rest := sum_le_sum (s := Wᶜ) (fun i _ => upper i)
  simp only [sum_const, Nat.nsmul_eq_mul, card_compl, Fintype.card_fin, cardW] at rest
  have hu := rootCap u
  have hv := rootCap v
  omega

/-- The ten neighbors of a degree-ten vertex improve the global square
bound by at least two each, since they all have degree at most eight. -/
private lemma degree_ten_edge_cap (K : SimpleGraph (Fin 22)) (v : Fin 22)
    (dv : K.degree v = 10) (neighbors : ∀ i, K.Adj v i → K.degree i ≤ 8)
    (squares : (∑ i, K.degree i ^ 2) + 374 ≤ 22 * K.edgeFinset.card) :
    K.edgeFinset.card ≤ 99 := by
  have point (i : Fin 22) :
      19 * K.degree i + (if i ∈ K.neighborFinset v then 2 else 0) ≤
        K.degree i ^ 2 + 90 := by
    by_cases hi : i ∈ K.neighborFinset v
    · have low := neighbors i ((K.mem_neighborFinset v i).mp hi)
      have h := square_lower (K.degree i) 8
      simp only [hi, if_true]
      omega
    · simpa [hi] using square_lower (K.degree i) 9
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_add_distrib, ← mul_sum, K.sum_degrees_eq_twice_card_edges,
    sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.reduceMul] at h
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, Nat.nsmul_eq_mul,
    K.card_neighborFinset_eq_degree, dv] at h
  omega

/-- The maximal graphs of maximum degree at most nine. -/
def H1 : Prop :=
  ∀ K : SimpleGraph (Fin 22), Maximal (fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) K →
    (∀ i, 7 ≤ K.degree i ∧ K.degree i ≤ 9) →
    (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9 →
    84 ≤ K.edgeFinset.card → K.edgeFinset.card ≤ 99 →
    (∀ v, (∑ i ∈ K.neighborFinset v, K.degree i) + 17 ≤ K.edgeFinset.card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34

/-- The maximal graphs of maximum degree ten. -/
def H2 : Prop :=
  ∀ K : SimpleGraph (Fin 22), Maximal (fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) K →
    (∀ i, 7 ≤ K.degree i ∧ K.degree i ≤ 10) → (∃ v, K.degree v = 10) →
    (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9 →
    88 ≤ K.edgeFinset.card → K.edgeFinset.card ≤ 99 →
    (∀ u v, K.Adj u v → K.degree u + K.degree v ≤ 18) →
    (∀ v, (∑ i ∈ K.neighborFinset v, K.degree i) + 17 ≤ K.edgeFinset.card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1.H2 := by
  intro small middle G tri least minG
  by_contra failure
  have fewG : (univ.filter (fun i => G.degree i ≤ 7)).card ≤ 9 := by
    by_contra! h
    exact failure (Or.inr h)
  obtain ⟨K, sub, sat⟩ := Finite.exists_le_maximal
    (p := fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) tri
  have de (i : Fin 22) : G.degree i ≤ K.degree i := G.degree_le_of_le sub
  have lower (i : Fin 22) : 7 ≤ K.degree i := (minG i).trans (de i)
  have few : (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9 :=
    (card_le_card (fun i hi => mem_filter.mpr
      ⟨mem_univ _, (de i).trans (mem_filter.mp hi).2⟩)).trans fewG
  have cutLower (c : Fin 22 → Bool) :
      34 ≤ ∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
    have h := least.2 (Set.mem_range_self c)
    refine h.trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_)))
    by_cases same : G.Adj i j ∧ c i = c j
    · simp [same, show K.Adj i j ∧ c i = c j from ⟨sub same.1, same.2⟩]
    · simp [same]
  have rootCap (v : Fin 22) : (∑ i ∈ K.neighborFinset v, K.degree i) + 17 ≤ K.edgeFinset.card := by
    have h := neighborhood_cut K sat.1 v
    dsimp only at h
    have hc := cutLower (fun i => decide (K.Adj v i))
    omega
  have squares := square_cap K rootCap
  have cap := edge_cap K squares
  have upper (v : Fin 22) : K.degree v ≤ 11 := by
    have h := sum_le_sum (s := K.neighborFinset v) (fun i _ => lower i)
    simp only [sum_const, Nat.nsmul_eq_mul, K.card_neighborFinset_eq_degree] at h
    have hc := rootCap v
    omega
  suffices cut : ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34 by
    obtain ⟨c, hc⟩ := cut
    exact (not_lt_of_ge (cutLower c)) hc
  have adjacent : ∀ u v, K.Adj u v → K.degree u + K.degree v ≤ 18 :=
    fun _ _ uv => adjacent_degree_cap K sat.1 upper rootCap uv
  have upper10 (v : Fin 22) : K.degree v ≤ 10 := by
    by_contra! big
    have dv := upper v
    have onlySeven : K.neighborFinset v ⊆ univ.filter (fun i => K.degree i ≤ 7) := by
      intro i hi
      have h := adjacent v i ((K.mem_neighborFinset v i).mp hi)
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    have h := (card_le_card onlySeven).trans few
    rw [K.card_neighborFinset_eq_degree] at h
    omega
  by_cases ten : ∃ v, K.degree v = 10
  · obtain ⟨v, dv⟩ := ten
    have nv : (K.neighborFinset v).card = 10 := (K.card_neighborFinset_eq_degree v).trans dv
    obtain ⟨floor, count⟩ := degree_floor K lower few (K.neighborFinset v)
    have root := rootCap v
    rw [nv] at floor
    have capped := degree_ten_edge_cap K v dv (fun i hi => by
      have h := adjacent v i hi
      omega) squares
    exact middle K sat (fun i => ⟨lower i, upper10 i⟩) ⟨v, dv⟩ few (by omega)
      capped adjacent rootCap
  · have upper9 (i : Fin 22) : K.degree i ≤ 9 := by
      have h : K.degree i ≠ 10 := fun hi => ten ⟨i, hi⟩
      have := upper10 i
      omega
    have floor := (degree_floor K lower few univ).1
    have ceiling := sum_le_sum (s := univ) (fun i _ => upper9 i)
    simp only [K.sum_degrees_eq_twice_card_edges, sum_const, card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul, Nat.reduceMul] at floor ceiling
    exact small K sat (fun i => ⟨lower i, upper9 i⟩) few (by omega) (by omega) rootCap

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1
