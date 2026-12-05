import OMAStatements.S_oeis_a103783

-- Reduction oeis-a103783.R1 of A103783: Primes of the form primorial P(k)*n-1 with minimal n, n>0, k>=2.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a103783: the range k <= 10, and the open tail

The (strong) conjecture asks, for every `k ≥ 2`, for some `1 ≤ n < p_k^2` with `p_k# * n - 1` prime. This splits it at
`k = 10`.

* `H1` (finite, provable): `2 ≤ k ≤ 10`, with least witnesses `n = 1, 1, 2, 1, 1, 2, 2, 3, 6`. The primes
  `5, 29, 419, 2309, 30029, 1021019, 19399379, 669278609, 38818159379` are certified by `norm_num`.
* `H2` (the open tail): every `k > 10`. Dirichlet's theorem gives some `n`, but `n < p_k^2` asks for a prime
  `≡ -1 (mod p_k#)` below `p_k# * p_k^2`. That is a Linnik-type bound for the modulus `p_k#`, far beyond what is known.

`main` combines them by cases on `k`.
-/

namespace OMA.R_oeis_a103783_R1

/-- Witnesses for `2 ≤ k ≤ 10`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 10 → ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr k ^ 2 ∧
    (primorial (OMA.S_oeis_a103783.pr k) * n - 1).Prime

/-- Witnesses for every `k > 10`. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 < k → ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr k ^ 2 ∧
    (primorial (OMA.S_oeis_a103783.pr k) * n - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103783.main := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 10
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a103783_R1
