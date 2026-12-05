import FormalConjectures.ErdosProblems.«200»

/-!
# Erdős Problem 200: an integer core for `L(N) = o(log N)`

The target asks that the longest arithmetic progression of primes in `[1, N]` has length
`L(N) = o(log N)` over the reals. `H2` is the integer core: for every `m ≥ 1`, eventually
`2 ^ (m L(N)) ≤ N`. `H1` is the bridge: taking logarithms, `m L(N) log 2 ≤ log N`; given `c > 0`, pick `m`
with `1/m < c log 2`, so `L(N) ≤ log N / (m log 2) ≤ c log N` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos200_erdos_200_R2

open Filter Asymptotics

/-- Bridge: the integer bounds `2 ^ (m L(N)) ≤ N` for every `m ≥ 1` give `L(N) = o(log N)`. -/
def H1 : Prop :=
  (∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ^ (m * Erdos200.longestPrimeArithmeticProgressions n) ≤ n) →
    (fun n : ℕ => (Erdos200.longestPrimeArithmeticProgressions n : ℝ)) =o[atTop] (fun n : ℕ => Real.log n)

/-- Integer core: for every `m ≥ 1`, eventually `2 ^ (m L(N)) ≤ N`. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ^ (m * Erdos200.longestPrimeArithmeticProgressions n) ≤ n

theorem main : H1 → H2 → type_of% @Erdos200.erdos_200 := fun h1 h2 => h1 h2

end OMA.R_Erdos200_erdos_200_R2
