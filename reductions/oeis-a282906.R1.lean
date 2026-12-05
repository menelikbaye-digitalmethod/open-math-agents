import OMAStatements.S_oeis_a282906

-- Reduction oeis-a282906.R1 of A282906: Expansion of 1/(1 - Sum{j>=1} x^(Sum{i=1..j} prime(i))).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a282906: the range n <= 10000, and the open tail

The target says every `n > 3` is a sum of at most 5 partial sums of primes `2, 5, 10, 17, 28, ...` (A007504). This
splits it at `n = 10000`.

* `H1` (finite, provable): `3 < n ≤ 10000`. Only the 67 partial sums up to `9854` (primes up to `331`) are needed,
  and every such `n` has an explicit representation by at most 5 of them. Exactly `13, 18, 59, 183` need five.
* `H2` (the open tail): every `n > 10000`. A007504 has counting function about `sqrt(2N / log N)`, thinner than the
  squares and with no polynomial structure, so being an additive basis of order 5 is open.

`main` combines them by cases on `n`.
-/

namespace OMA.R_oeis_a282906_R1

/-- At most 5 partial sums of primes for `3 < n ≤ 10000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 10000 → ∃ (r : ℕ) (b : Fin r → ℕ), r ≤ 5 ∧
    (∀ i, OMA.S_oeis_a282906.IsPrimePartialSum (b i)) ∧ ∑ i, b i = n

/-- At most 5 partial sums of primes for every `n > 10000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → ∃ (r : ℕ) (b : Fin r → ℕ), r ≤ 5 ∧
    (∀ i, OMA.S_oeis_a282906.IsPrimePartialSum (b i)) ∧ ∑ i, b i = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282906.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 10000
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a282906_R1
