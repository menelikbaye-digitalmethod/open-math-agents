import Mathlib

/-!
# Minimum algebraic connectivity and maximum diameter: the Aldous--Fill conjecture

Source: https://arxiv.org/abs/2212.03571
Credit: @journeyseeker29-dotcom

Abstract (Abdi, Ghorbani): Aldous and Fill (2002) conjectured that the maximum relaxation time
for the random walk on a connected regular graph with `n` vertices is `(1 + o(1)) 3n²/(2π²)`.
The paper relates this to the Guiduli--Mohar conjecture and to the structure of graphs with
minimum algebraic connectivity. We state the Aldous--Fill conjecture, the precise conjecture
around which the paper is organised.

## Formalization notes

* Graphs are simple graphs on `Fin n`. For a connected `d`-regular graph `G`, the random walk
  has transition matrix `A/d`; its relaxation time is `1 / (1 - λ₂(A/d)) = d / μ(G)`, where
  `μ(G)` is the algebraic connectivity (second smallest Laplacian eigenvalue). This is the
  relaxation time of the continuous-time walk used by Aldous and Fill, and the convention of the
  paper (relaxation time `d/μ`).
* `μ(G)` is given by the Courant--Fischer characterisation:
  `μ(G) = inf { xᵀ L x / xᵀ x : x ≠ 0, ∑ x = 0 }`, with `xᵀ L x = ∑_{uv ∈ E} (x u - x v)²`.
  This equals the second smallest eigenvalue of `G.lapMatrix ℝ`.
* The maximum ranges over all degrees `d` and all connected `d`-regular graphs on `n` vertices
  (a finite set; for `n ≥ 3` the cycle shows it is nonempty).
* `(1 + o(1)) f(n)` is stated as: the ratio of the maximum to `3n²/(2π²)` tends to `1`.
-/

open Finset

namespace OMA.S_arxiv_2212_03571

/-- The Laplacian quadratic form `xᵀ L x = ∑_{uv ∈ E} (x u - x v)²`
(each edge is counted twice in the double sum, hence the factor `1/2`). -/
noncomputable def lapForm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u, ∑ v, if G.Adj u v then (x u - x v) ^ 2 else 0

/-- Algebraic connectivity `μ(G)` via Courant--Fischer: the infimum of the Rayleigh quotient of
the Laplacian over nonzero vectors orthogonal to the all-ones vector. -/
noncomputable def algConn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  ⨅ x : {x : Fin n → ℝ // x ≠ 0 ∧ ∑ i, x i = 0},
    lapForm G x.1 / ∑ i, x.1 i ^ 2

/-- The relaxation times `d / μ(G)` of the random walks on connected `d`-regular graphs on
`n` vertices. -/
def relaxTimes (n : ℕ) : Set ℝ :=
  {t | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (d : ℕ),
      G.Connected ∧ G.IsRegularOfDegree d ∧ t = (d : ℝ) / algConn G}

/-- Aldous--Fill conjecture: the maximum relaxation time of the random walk on a connected regular
graph with `n` vertices is `(1 + o(1)) 3n²/(2π²)`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => sSup (relaxTimes n) / (3 * (n : ℝ) ^ 2 / (2 * Real.pi ^ 2)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_arxiv_2212_03571
