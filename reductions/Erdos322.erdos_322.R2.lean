import FormalConjectures.ErdosProblems.«322»

/-!
# Erdős Problem 322: an integer core with exponent `1/m`

The target asks, for each `k ≥ 3`, for a real `c > 0` with `n ^ c < r_k(n)` for infinitely many `n`.
`H2` is the integer core with `c = 1/m`: for each `k ≥ 3` there is `m ≥ 1` with `n < r_k(n) ^ m` for
infinitely many `n` (all powers natural). `H1` is the bridge: taking `m`-th roots with real powers,
`n ^ (1/m) < (r_k(n) ^ m) ^ (1/m) = r_k(n)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos322_erdos_322_R2

open Filter Asymptotics

/-- Bridge: the integer bound `n < r_k(n) ^ m` infinitely often gives `n ^ (1/m) < r_k(n)` infinitely often. -/
def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∃ m : ℕ, 0 < m ∧ {n : ℕ | n < Erdos322.representationCount k n ^ m}.Infinite) →
    ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount k n}.Infinite

/-- Integer core: for each `k ≥ 3`, some `m ≥ 1` has `n < r_k(n) ^ m` for infinitely many `n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ m : ℕ, 0 < m ∧ {n : ℕ | n < Erdos322.representationCount k n ^ m}.Infinite

theorem main : H1 → H2 → type_of% @Erdos322.erdos_322 := fun h1 h2 => h1 h2

end OMA.R_Erdos322_erdos_322_R2
