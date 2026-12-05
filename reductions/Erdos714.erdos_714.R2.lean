import FormalConjectures.ErdosProblems.«714»

/-!
# Erdős Problem 714: an integer core for `ex(n, K_{r,r}) ≫ n^(2 - 1/r)`

The target asks for a real `c > 0` with `c n^(2 - 1/r) ≤ ex(n, K_{r,r})` for large `n` (real power).
`H2` is the integer core: a positive integer `C` with `n^(2r-1) ≤ C^r ex(n, K_{r,r})^r` for large `n`.
`H1` is the bridge: `(n^(2 - 1/r))^r = n^(2r-1)` for real powers, so with `c = 1/C` the `r`-th power
of `c n^(2 - 1/r)` is at most `ex^r`, and `r`-th roots are monotone.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos714_erdos_714_R2

open Filter SimpleGraph

/-- Bridge: the integer `r`-th power bound implies the real `n^(2 - 1/r)` lower bound. -/
def H1 : Prop :=
  (∀ r : ℕ, 2 ≤ r → ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
      n ^ (2 * r - 1) ≤ C ^ r * extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) ^ r) →
    ∀ r : ℕ, 2 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ)

/-- Integer core: `n^(2r-1) ≤ C^r ex(n, K_{r,r})^r` for large `n`, for every `r ≥ 2`. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (2 * r - 1) ≤ C ^ r * extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) ^ r

theorem main : H1 → H2 → type_of% @Erdos714.erdos_714 := fun h1 h2 => h1 h2

end OMA.R_Erdos714_erdos_714_R2
