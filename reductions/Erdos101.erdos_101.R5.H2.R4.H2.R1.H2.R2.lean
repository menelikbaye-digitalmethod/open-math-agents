import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R1

/-! Triangle removal for the graph of pairs on selected four-point lines. -/
namespace OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5

/-- Triangle removal in incidence form. Choose three vertices on each block.
Linearity makes the chosen triangles edge-disjoint. Only constantly many triples
per block can lie inside a single block, so the cubic surplus has three
distinct supporting blocks. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (P B : Type) (V : Finset P) (A : Finset B) (I : B → P → Prop),
      N ≤ V.card → (∀ L ∈ A, (V.filter (I L)).card = 4) →
      (∀ p ∈ V, ∀ q ∈ V, p ≠ q → ∀ L ∈ A, ∀ M ∈ A,
        I L p → I L q → I M p → I M q → L = M) →
      ε * (V.card : ℝ) ^ 2 ≤ A.card →
      δ * (V.card : ℝ) ^ 3 ≤ (({z : P × P × P | z.1 ∈ V ∧ z.2.1 ∈ V ∧ z.2.2 ∈ V ∧
        ∃ L ∈ A, ∃ M ∈ A, ∃ K ∈ A, L ≠ M ∧ M ≠ K ∧ K ≠ L ∧
        z.1 ≠ z.2.1 ∧ z.2.1 ≠ z.2.2 ∧ z.2.2 ≠ z.1 ∧
        I L z.1 ∧ I L z.2.1 ∧ I M z.2.1 ∧ I M z.2.2 ∧ I K z.2.2 ∧ I K z.1} : Set (P × P × P)).ncard : ℝ)

/-- Sparsity of ordered vertex triangles whose three different side lines
each admit a marked point in every strip. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ t a b d : ℝ, a < b → b < d →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∀ J ∈ [Set.Iio a, Set.Ioo a b, Set.Ioo b d, Set.Ioi d],
          ∃ p ∈ V, p ∈ L ∧ p 0 + t * p 1 ∈ J) →
      (({z : ℝ² × ℝ² × ℝ² | z.1 ∈ V ∧ z.2.1 ∈ V ∧ z.2.2 ∈ V ∧
        ∃ L ∈ A, ∃ M ∈ A, ∃ K ∈ A, L ≠ M ∧ M ≠ K ∧ K ≠ L ∧
        z.1 ≠ z.2.1 ∧ z.2.1 ≠ z.2.2 ∧ z.2.2 ≠ z.1 ∧
        z.1 ∈ L ∧ z.2.1 ∈ L ∧ z.2.1 ∈ M ∧ z.2.2 ∈ M ∧ z.2.2 ∈ K ∧ z.1 ∈ K} : Set (ℝ² × ℝ² × ℝ²)).ncard : ℝ)
          < δ * (V.card : ℝ) ^ 3

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1.H2 := by
  intro removal sparse ε hε
  obtain ⟨δ, hδ, n, many⟩ := removal ε hε
  obtain ⟨m, few⟩ := sparse δ hδ
  refine ⟨max n m, ?_⟩
  intro V A hn hfive t a b d hab hbd hA
  apply lt_of_not_ge
  intro hdense
  have upper := few V A (le_trans (le_max_right ..) hn) hfive t a b d hab hbd hA
  have lower := many ℝ² (AffineSubspace ℝ ℝ²) V A (fun L p => p ∈ L)
    (le_trans (le_max_left ..) hn) (fun L hL => four_points (hA L hL).1)
    (fun p _ q _ hpq L hL M hM hpL hqL hpM hqM =>
      (line_through (hA L hL).1 hpL hqL hpq).symm.trans
        (line_through (hA M hM).1 hpM hqM hpq)) hdense
  exact (not_lt_of_ge lower) upper

end OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R2
