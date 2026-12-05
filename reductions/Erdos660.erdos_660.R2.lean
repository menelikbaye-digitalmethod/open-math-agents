import FormalConjectures.ErdosProblems.«660»

/-!
# Erdős Problem 660: an integer core for `(1 - o(1)) n/2` distinct distances

The target is: for every real `ε > 0`, for large `n`, the vertices of every `n`-vertex convex
polyhedron in `ℝ³` determine at least `(1 - ε) n/2` distinct distances. `H2` is the integer core:
for every natural `k`, for large `n`, `k n ≤ 2 (k + 1) D(P)`, i.e. `D(P) ≥ (1 - 1/(k+1)) n/2`.
`H1` is the bridge: choose `k` with `1/(k+1) < ε`, so `1 - ε ≤ k/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos660_erdos_660_R2

open scoped EuclideanGeometry

/-- Bridge: `k n ≤ 2 (k+1) D(P)` for every `k` (eventually) gives `(1 - ε) n/2 ≤ D(P)` for every `ε > 0`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
      P.card = n → Erdos660.IsPolyhedronVertices P → k * n ≤ 2 * (k + 1) * distinctDistances P) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
      P.card = n → Erdos660.IsPolyhedronVertices P →
      (1 - ε) * ((n : ℝ) / 2) ≤ (distinctDistances P : ℝ)

/-- Integer core: for every natural `k`, for large `n`, every polyhedral `P` with `n` vertices has `k n ≤ 2 (k+1) D(P)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P → k * n ≤ 2 * (k + 1) * distinctDistances P

theorem main : H1 → H2 → type_of% @Erdos660.erdos_660 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos660_erdos_660_R2
