import Mathlib

/-!
# Embedding metric trees into `(ℝⁿ, d_∞)`

arXiv 2002.00062 (Isometric Embeddings of Finite Metric Trees into `(ℝⁿ, d₁)` and
`(ℝⁿ, d_∞)`) shows that a finite star tree with at most `2ⁿ` leaves embeds isometrically into
`(ℝⁿ, d_∞)`, and that a finite metric tree with more than `2ⁿ` leaves does not. This file states
both results for the vertex sets of the trees:

* the star with centre `none` and leaves `some i` at distance `r i > 0` from the centre (two
  distinct leaves at distance `r i + r j`) embeds isometrically into `(ℝⁿ, d_∞)` when it has at
  most `2ⁿ` leaves (and `n ≥ 1`);
* a finite tree with unit edge lengths, whose vertex set carries the graph distance, has at most
  `2ⁿ` leaves (vertices of degree one) if it embeds isometrically into `(ℝⁿ, d_∞)`.

In Mathlib the metric on `Fin n → ℝ` is the sup metric `d_∞`.
-/

namespace OMA.S_arxiv_2002_00062

/-- The metric of the star tree with leaves `Fin k` at distances `r i` from the centre `none`. -/
def starDist {k : ℕ} (r : Fin k → ℝ) : Option (Fin k) → Option (Fin k) → ℝ
  | none, none => 0
  | none, some i => r i
  | some i, none => r i
  | some i, some j => if i = j then 0 else r i + r j

/-- Stars with at most `2ⁿ` leaves embed isometrically into `(ℝⁿ, d_∞)`, and a finite tree that
embeds isometrically into `(ℝⁿ, d_∞)` has at most `2ⁿ` leaves. -/
theorem main :
    (∀ (n k : ℕ), 1 ≤ n → k ≤ 2 ^ n → ∀ r : Fin k → ℝ, (∀ i, 0 < r i) →
      ∃ f : Option (Fin k) → (Fin n → ℝ), ∀ p q, dist (f p) (f q) = starDist r p q) ∧
    (∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → ∀ f : V → (Fin n → ℝ), (∀ u v, dist (f u) (f v) = G.dist u v) →
      (Finset.univ.filter (fun v => G.degree v = 1)).card ≤ 2 ^ n) := by
  sorry

end OMA.S_arxiv_2002_00062
