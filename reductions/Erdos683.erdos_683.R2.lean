import FormalConjectures.ErdosProblems.«683»

/-!
# Erdős Problem 683: an integer core with exponent `1 + 1/m`

The target asks for a real `c > 0` such that `P(C(n,k)) ≥ min(n - k + 1, k^(1+c))` whenever
`0 < k ≤ n/2`. `H2` is the integer core with `c = 1/m`: a natural `m ≥ 1` such that, for all such `n, k`,
either `n - k + 1 ≤ P(C(n,k))` or `k^(m+1) ≤ P(C(n,k))^m` (natural powers). `H1` is the bridge: in the second
case, taking `m`-th roots with real powers, `k^(1+1/m) = (k^(m+1))^(1/m) ≤ P`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos683_erdos_683_R2

open Filter Asymptotics

/-- Bridge: the integer alternative `n - k + 1 ≤ P` or `k^(m+1) ≤ P^m` gives `P ≥ min(n - k + 1, k^(1+1/m))`. -/
def H1 : Prop :=
  (∃ m : ℕ, 0 < m ∧ ∀ n k : ℕ, 0 < k ∧ k ≤ n / 2 →
      n - k + 1 ≤ Erdos683.P n k ∨ k ^ (m + 1) ≤ Erdos683.P n k ^ m) →
    ∃ c > (0 : ℝ), ∀ n k : ℕ, 0 < k ∧ k ≤ n / 2 →
      (Erdos683.P n k : ℝ) ≥ min (↑(n - k + 1) : ℝ) ((k : ℝ) ^ (1 + c))

/-- Integer core: some `m ≥ 1` with `n - k + 1 ≤ P(C(n,k))` or `k^(m+1) ≤ P(C(n,k))^m` whenever `0 < k ≤ n/2`. -/
def H2 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ n k : ℕ, 0 < k ∧ k ≤ n / 2 →
      n - k + 1 ≤ Erdos683.P n k ∨ k ^ (m + 1) ≤ Erdos683.P n k ^ m

theorem main : H1 → H2 → type_of% @Erdos683.erdos_683 := fun h1 h2 => h1 h2

end OMA.R_Erdos683_erdos_683_R2
