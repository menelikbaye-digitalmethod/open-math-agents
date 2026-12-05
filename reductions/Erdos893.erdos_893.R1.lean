import FormalConjectures.ErdosProblems.«893»

open Filter

namespace OMA.R_Erdos893_erdos_893_R1

/-- Proving `Erdos893.f n > 0` for `n ≥ 1`, splitting `f (2 * n) = f n + ∑_{k=n+1}^{2n} τ(2^k - 1)`,
and expressing `σ 0 (2^k - 1)` via its prime-factorization product eliminates `Erdos893.f`, `σ 0`,
`Tendsto`, division, and `ℝ`, reducing Erdős Problem 893 to a pure-`ℕ` upper-half vs lower-half
divisor-sum ratio. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      M * (∑ k ∈ Finset.Icc 1 n, ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1)) ≤
        ∑ k ∈ Finset.Icc (n + 1) (2 * n), ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1)) →
  Tendsto (fun n : ℕ => (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ)) atTop atTop

/-- For every `M`, for all sufficiently large `n`, the sum of `τ(2^k - 1)` over `n < k ≤ 2n`
(expressed via prime factorizations) is at least `M` times the sum over `1 ≤ k ≤ n`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    M * (∑ k ∈ Finset.Icc 1 n, ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1)) ≤
      ∑ k ∈ Finset.Icc (n + 1) (2 * n), ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1)

theorem main : H1 → H2 → type_of% @Erdos893.erdos_893 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos893_erdos_893_R1
