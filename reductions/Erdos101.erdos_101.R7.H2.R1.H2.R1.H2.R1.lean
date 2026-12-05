import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R1

/-! Count common right endpoints of pairs of rich secant pencils. -/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- A dense bipartite relation has quadratically many distinct ordered
pairs of left vertices with linearly many common right neighbors.
Double count wedges and discard pairs of small codegree. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (V : Type) (W A B : Finset V) (E : V → V → Prop),
      N ≤ W.card → A ⊆ W → B ⊆ W →
      ε * (W.card : ℝ) ^ 2 ≤ ((A ×ˢ B).filter (fun ps => E ps.1 ps.2)).card →
      δ * (W.card : ℝ) ^ 2 ≤ ((A ×ˢ A).filter (fun pq =>
        pq.1 ≠ pq.2 ∧ δ * (W.card : ℝ) ≤
          (B.filter (fun s => E pq.1 s ∧ E pq.2 s)).card)).card

/-- Two distinct left centers determine two pencils of secants. Bound
the number of center pairs whose pencils have linearly many common
right-strip points, with both secants meeting both middle strips in W. -/
def H2 : Prop :=
  ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ N : ℕ,
    ∀ (W : Finset ℝ²) (lam : ℝ), N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      lam ≠ 0 → lam ≠ 1 →
      (∀ f ∈ ({fun p : ℝ² => p 0, fun p => p 1, fun p => p 1 - p 0,
        fun p => p 1 - lam * p 0} : Finset (ℝ² → ℝ)),
        ∃ C : Finset ℝ, η * (W.card : ℝ) ≤ C.card ∧
          ∀ t ∈ C, 3 ≤ (W.filter (fun p => f p = t)).card) →
      ∀ a b c : ℝ, a < b → b < c →
        let A := W.filter (fun p => p 0 < a)
        let B := W.filter (fun s => c ≤ s 0)
        let passes := fun (p s u : ℝ²) =>
          (s 0 - p 0) * (u 1 - p 1) = (s 1 - p 1) * (u 0 - p 0)
        let rich := fun (p s : ℝ²) =>
          (∃ q ∈ W, a ≤ q 0 ∧ q 0 < b ∧ passes p s q) ∧
          (∃ r ∈ W, b ≤ r 0 ∧ r 0 < c ∧ passes p s r)
        (((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2 ∧ δ * (W.card : ℝ) ≤
          (B.filter (fun s => rich pq.1 s ∧ rich pq.2 s)).card)).card : ℝ) <
          δ * (W.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1.H2 := by
  intro wedges pencils η ε hη hε
  obtain ⟨δ, hδ, N, count⟩ := wedges ε hε
  obtain ⟨M, bound⟩ := pencils η δ hη hδ
  refine ⟨max N M, ?_⟩
  intro W lam hW hnc h0 h1 hf a b c hab hbc
  let A := W.filter (fun p => p 0 < a)
  let B := W.filter (fun s => c ≤ s 0)
  let passes := fun (p s u : ℝ²) =>
    (s 0 - p 0) * (u 1 - p 1) = (s 1 - p 1) * (u 0 - p 0)
  let rich := fun (p s : ℝ²) =>
    (∃ q ∈ W, a ≤ q 0 ∧ q 0 < b ∧ passes p s q) ∧
    (∃ r ∈ W, b ≤ r 0 ∧ r 0 < c ∧ passes p s r)
  apply lt_of_not_ge
  intro dense
  have lower := count ℝ² W A B rich ((le_max_left N M).trans hW)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) (by
      convert dense using 0 <;> dsimp only [A, B, rich, passes] <;> congr!)
  have upper := bound W lam ((le_max_right N M).trans hW) hnc h0 h1 hf a b c hab hbc
  apply not_lt_of_ge lower
  convert upper using 0 <;> dsimp only [A, B, rich, passes] <;> congr!

end OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1_H2_R1
