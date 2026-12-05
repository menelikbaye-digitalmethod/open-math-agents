import FormalConjectures.ErdosProblems.«572»

/-!
# Erdős Problem 572: an integer core for `ex(n, C_{2k}) ≫ n^(1 + 1/k)`

The target asks for a real `c > 0` with `c n^(1 + 1/k) ≤ ex(n, C_{2k})` for large `n` (real power).
`H2` is the integer core: a positive integer `C` with `n^(k+1) ≤ C^k ex(n, C_{2k})^k` for large `n`
(natural powers only). `H1` is the bridge: `(n^(1+1/k))^k = n^(k+1)` for real powers, so with
`c = 1/C` the `k`-th power of `c n^(1+1/k)` is `n^(k+1)/C^k ≤ ex^k`, and `k`-th roots are monotone.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos572_erdos_572_R2

open Filter

/-- Bridge: the integer `k`-th power bound implies the real `n^(1 + 1/k)` lower bound. -/
def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
      n ^ (k + 1) ≤ C ^ k * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) ^ k) →
    ∀ (k : ℕ) (_ : 3 ≤ k),
    ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤
        (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ)

/-- Integer core: `n^(k+1) ≤ C^k ex(n, C_{2k})^k` for large `n`, for every `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (k + 1) ≤ C ^ k * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) ^ k

theorem main : H1 → H2 → type_of% @Erdos572.erdos_572 := fun h1 h2 => h1 h2

end OMA.R_Erdos572_erdos_572_R2
