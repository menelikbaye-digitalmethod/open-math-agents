import Mathlib

/-!
# OEIS A060715: primes between p and 2p and the divisor process of A226770

Source: https://oeis.org/A060715
`a(n)` is the number of primes between `n` and `2n` exclusive (offset 1, terms 0, 1, 1, 2, 1, 2, ...).
A226859(n) is the number of prime sums in the process described in A226770: take the divisors `d`
of `n + 1`, then the divisors of the numbers `n + d` that did not appear earlier, and so on until
no new divisor appears; A226859(n) counts the primes among the sums `n + d` (offset 1, terms
1, 1, 1, 1, 1, 1, 2, 1, 3, ...).
Conjecture (Vladimir Shevelev, Jun 27 2013): for prime `n`, conjecturally `a(n) = A226859(n)`.

Conventions. The name of A226770 uses proper divisors `> 1`, while the Mathematica program of
A226859 uses all divisors below the number (`Most[Divisors[...]]`), so `1` is included; the listed
terms of A226859 follow the program (A226859(2) = 1, where the reading without `1` gives `0` and
`a(2) = 1`). `main` follows the program: `D n` is the least set that contains every divisor
`d < n + 1` of `n + 1` and, for each `d` in it, every divisor `e < n + d` of `n + d`. For primes
`n ≥ 3` both readings give the same count, since `n + 1` is then not prime. A226859(n) is the
number of `d ∈ D n` with `n + d` prime (distinct `d` give distinct sums); `D n ⊆ [1, n]`, so the
count is finite. These definitions reproduce the 81 listed terms of A226859 and the first 40 terms
of A060715, and the conjecture holds for every prime below 3000.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a060715

/-- A060715: the number of primes strictly between `n` and `2n`. -/
def a (n : ℕ) : ℕ := ((Finset.Ioo n (2 * n)).filter Nat.Prime).card

/-- The divisors produced by the process of A226770, with `1` included as in the program of
A226859: the least set containing the divisors `< n + 1` of `n + 1` and closed under taking the
divisors `< n + d` of `n + d`. -/
def D (n : ℕ) : Set ℕ :=
  ⋂₀ {S : Set ℕ | (∀ d, d ∣ n + 1 → d < n + 1 → d ∈ S) ∧
    ∀ d ∈ S, ∀ e, e ∣ n + d → e < n + d → e ∈ S}

/-- A226859: the number of prime sums `n + d`, `d ∈ D n`. -/
noncomputable def primeSums (n : ℕ) : ℕ := Set.ncard {d ∈ D n | (n + d).Prime}

theorem main : ∀ n : ℕ, n.Prime → a n = primeSums n := by
  sorry

end OMA.S_oeis_a060715
