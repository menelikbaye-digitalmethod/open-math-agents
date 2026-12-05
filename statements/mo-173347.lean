import Mathlib

/-!
# Connectivity of points sampled in a grid (MathOverflow 173347)

Suppose an `n x n` square is partitioned into `n^2` unit squares `S_{i,j} = [i, i+1] x [j, j+1]`,
and a point `X_{i,j}` is sampled uniformly at random from each `S_{i,j}`. Two nodes are joined
in `G` when their Euclidean distance is at most `r`.

Formalized here are the sharp deterministic and asymptotic connectivity thresholds from the
MathOverflow answers (Karl Fabian and Adam P. Goucher):
1. For `r >= sqrt 5` and `n >= 1`, `G` is always connected (hence connected with probability `1`).
2. For `r < 1 / 3`, every connected component of `G` has at most `4` vertices, so for `n >= 3`,
   `G` is never connected (hence connected with probability `0`).
3. For any `r < sqrt 5`, the connectivity probability decays exponentially in `(n / 6)^2` and
   tends to `0` as `n -> infty`.

Source: https://mathoverflow.net/questions/173347
-/

namespace OMA.S_mo_173347

open MeasureTheory Set Filter
open scoped Topology

/-- The `(i, j)` unit square `[i, i + 1] × [j, j + 1]` in `ℝ × ℝ`. -/
def unitSquare (i j : ℕ) : Set (ℝ × ℝ) :=
  Icc (i : ℝ) (i + 1) ×ˢ Icc (j : ℝ) (j + 1)

/-- Euclidean distance on `ℝ × ℝ`. -/
noncomputable def euclidDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- The geometric random graph on `Fin n × Fin n` with radius `r`. -/
def connGraph {n : ℕ} (X : Fin n × Fin n → ℝ × ℝ) (r : ℝ) :
    SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.fromRel fun u v => euclidDist (X u) (X v) ≤ r

/-- Product uniform probability measure on configurations `(X_{i,j}) ∈ ∏ S_{i,j}`. -/
noncomputable def gridMeasure (n : ℕ) : Measure (Fin n × Fin n → ℝ × ℝ) :=
  Measure.pi fun c => volume.restrict (unitSquare c.1 c.2)

/-- Probability that the geometric graph `connGraph X r` is connected. -/
noncomputable def connProb (n : ℕ) (r : ℝ) : ℝ :=
  (gridMeasure n).real {X | (connGraph X r).Connected}

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, Real.sqrt 5 ≤ r →
      (∀ X : Fin n × Fin n → ℝ × ℝ, (∀ c, X c ∈ unitSquare c.1 c.2) →
        (connGraph X r).Connected) ∧
      connProb n r = 1) ∧
    (∀ n : ℕ, ∀ r : ℝ, r < 1 / 3 →
      ∀ X : Fin n × Fin n → ℝ × ℝ, (∀ c, X c ∈ unitSquare c.1 c.2) →
        ∀ c, ({v | (connGraph X r).Reachable c v} : Set (Fin n × Fin n)).encard ≤ 4) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ r : ℝ, r < 1 / 3 →
      (∀ X : Fin n × Fin n → ℝ × ℝ, (∀ c, X c ∈ unitSquare c.1 c.2) →
        ¬ (connGraph X r).Connected) ∧
      connProb n r = 0) ∧
    (∀ r : ℝ, r < Real.sqrt 5 →
      (∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ n : ℕ, connProb n r ≤ (1 - p) ^ ((n / 6) ^ 2)) ∧
      Tendsto (fun n : ℕ => connProb n r) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_173347
