import OMAStatements.S_oeis_a353008

-- Reduction oeis-a353008.R1 of A353008: a(n) is the smallest positive k such that k^2 + 1 has 2*n divisors, or -1 if no such k exists.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Separate the finite range `n ≤ 32` from the open tail.

* `H1` says that for every `1 ≤ n ≤ 32` some `k ≥ 1` has `τ(k^2 + 1) = 2n`. It is a finite
  check with the witnesses of the OEIS data (up to `a(31) ≈ 2.4 * 10^21`): each `k^2 + 1` is
  factored into certified primes (at most 23 digits) and `τ` is read off the exponents.
* `H2` is the open core: every `n > 32` occurs. For a prime `n` this needs
  `k^2 + 1 = r^(n-1) * s` with `r`, `s` prime (Lebesgue excludes `k^2 + 1 = r^(2n-1)`), a
  Landau-type question about primes of the form `(k^2 + 1) / r^(n-1)`.
-/

namespace OMA.R_oeis_a353008_R1

open OMA.S_oeis_a353008

/-- Every `1 ≤ n ≤ 32` is attained. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 32 → ∃ k : ℕ, IsWitness n k

/-- The open tail: every `n > 32` is attained. -/
def H2 : Prop := ∀ n : ℕ, 32 < n → ∃ k : ℕ, IsWitness n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353008.main := by
  intro h1 h2 n hn
  have hex : ∃ k : ℕ, IsWitness n k := by
    by_cases h : n ≤ 32
    · exact h1 n hn h
    · exact h2 n (by omega)
  unfold a
  rw [dif_pos hex]
  omega

end OMA.R_oeis_a353008_R1
