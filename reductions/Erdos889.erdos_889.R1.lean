import FormalConjectures.ErdosProblems.«889»

open Filter
open scoped Topology

namespace OMA.R_Erdos889_erdos_889_R1

/-- Proving that a prime factor `p ∣ n + k` avoids dividing `n + i` for all `0 ≤ i < k` if and
only if `k < p` collapses `Erdos889.v n k` to `((n + k).primeFactors.filter (fun p => k < p)).card`,
eliminating the inner divisibility quantifier, `Erdos889.v`, `Erdos889.v₀`, `⨆`, `ℕ∞`, and
`Tendsto`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ k : ℕ, M ≤ ((n + k).primeFactors.filter (fun p => k < p)).card) →
  Tendsto Erdos889.v₀ atTop (𝓝 ⊤)

/-- For every `M`, for all sufficiently large `n`, there exists `k` such that `n + k` has at
least `M` distinct prime factors strictly greater than `k`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ k : ℕ, M ≤ ((n + k).primeFactors.filter (fun p => k < p)).card

theorem main : H1 → H2 → type_of% @Erdos889.erdos_889 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos889_erdos_889_R1
