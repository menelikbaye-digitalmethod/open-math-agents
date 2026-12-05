import FormalConjectures.ErdosProblems.«1137»

/-!
# Erdős Problem 1137: an integer core for the ratio limit

With `P(x) = max_{n<x} d_n d_{n-1}` and `G(x) = max_{n<x} d_n` (`d_n` the prime gaps), the target is
`P(x) / G(x)² → 0`. `H2` is the integer core: for every natural `M`, for all large `x`,
`M · P(x) ≤ G(x)²`. `H1` is the bridge: the ratio is nonnegative and at most `1/M` eventually
(also when `G(x) = 0`, where the real quotient is `0`), and `M` is chosen with `1/M < ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1137_erdos_1137_R2

open Filter Finset
open scoped Topology

/-- Bridge: `M P(x) ≤ G(x)²` eventually for every `M` gives `P(x)/G(x)² → 0`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ x ≥ N,
      M * (range x).sup (fun n ↦ (primeGap n) * (primeGap (n - 1))) ≤ ((range x).sup primeGap) ^ 2) →
    Tendsto (fun x ↦
       (((range x).sup (fun n ↦ (primeGap n) * (primeGap (n - 1))) : ℕ) : ℝ) /
       (((range x).sup primeGap : ℕ) : ℝ) ^ 2) atTop (𝓝 0)

/-- Integer core: for every `M`, eventually `M · P(x) ≤ G(x)²`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ x ≥ N,
    M * (range x).sup (fun n ↦ (primeGap n) * (primeGap (n - 1))) ≤ ((range x).sup primeGap) ^ 2

theorem main : H1 → H2 → type_of% @Erdos1137.erdos_1137 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1137_erdos_1137_R2
