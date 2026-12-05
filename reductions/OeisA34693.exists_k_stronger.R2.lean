import FormalConjectures.OEIS.«34693»

/-!
# OEIS A034693, `exists_k_stronger`: an integer core

The statement asks, for every `n > 0`, for `k < 1 + (n^(1/4))^3` with `n k + 1` prime. `H2` is
the integer core with the real root removed: `(k - 1)^4 < n^3` in natural numbers (truncated
subtraction). `H1` is the bridge: for `k ≤ 1` the real bound holds because `n^(1/4) > 0`, and for
`k > 1` the inequality `(k - 1)^4 < n^3 = ((n^(1/4))^3)^4` gives `k - 1 < (n^(1/4))^3`.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA34693_exists_k_stronger_R2

/-- Integer core: for every `n > 0` some `k` with `(k - 1)^4 < n^3` and `n k + 1` prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime

/-- Bridge: the integer core gives the statement with the real fourth root. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime) →
  ∀ {n : ℕ}, 0 < n → ∃ k : ℕ, (k : ℝ) < 1 + (Real.nthRoot 4 n) ^ 3 ∧ (n * k + 1).Prime

theorem main : H1 → H2 → type_of% @OeisA34693.exists_k_stronger := fun h1 h2 => h1 h2

end OMA.R_OeisA34693_exists_k_stronger_R2
