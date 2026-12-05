import FormalConjectures.ErdosProblems.«564»

/-!
# Erdős Problem 564: an integer core for the double-exponential lower bound

The target asks for a real `c > 0` with `2 ^ 2 ^ (c n) ≤ R₃(n)` for all large `n`, with real powers.
`H2` is the pure-`ℕ` core: a positive integer `c` with `2 ^ 2 ^ ⌊n / c⌋ ≤ R₃(n)` (natural powers,
truncated division) for all large `n`. `H1` is the bridge from that core to the real statement:
taking the real constant `1 / (2 c)`, the bound `n / (2 c) ≤ ⌊n / c⌋` holds once `n ≥ c`, and
monotonicity of real powers with base `2` transfers the integer inequality.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos564_erdos_564_R3

open Filter Combinatorics

/-- Bridge: the integer double-exponential bound with truncated exponent implies the real one. -/
def H1 : Prop :=
  (∃ c : ℕ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ^ 2 ^ (n / c) ≤ hypergraphRamsey 3 n) →
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ hypergraphRamsey 3 n

/-- Integer core: some positive integer `c` has `2 ^ 2 ^ ⌊n / c⌋ ≤ R₃(n)` for all large `n`. -/
def H2 : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ^ 2 ^ (n / c) ≤ hypergraphRamsey 3 n

theorem main : H1 → H2 → type_of% @Erdos564.erdos_564 := fun h1 h2 => h1 h2

end OMA.R_Erdos564_erdos_564_R3
