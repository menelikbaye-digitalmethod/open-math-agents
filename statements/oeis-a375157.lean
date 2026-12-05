import Mathlib

/-!
# A375157: The number of pairs of 3x3 matrices with elements from 0 to n such that the matrix product results in each element being the concatenation of the corresponding terms in base n.

Source: https://oeis.org/A375157
Credit: @ssepic

The conjecture (comment section): "Conjecture: For n that is not prime, a(n) > a(PrimePi(n)),
where PrimePi() is the prime counting function." The sequence has offset 2.

Reading of the definition. The entries are base-`n` digits, i.e. `0, ..., n-1` (`Fin n`), and
the concatenation of the digits `x` and `y` in base `n` is the number `n * x + y` (a leading
digit `0` just gives `y`, as in the entry's example, where the entry 2 of the product is written
`2_3` for the pair of digits `0, 2`). So `a(n)` counts the pairs `(A, B)` of `3 X 3` matrices with
entries in `{0, ..., n-1}` whose product (computed over the natural numbers) satisfies
`(A * B) i j = n * A i j + B i j` for all `i, j`. With this reading, a brute-force count gives
`a(2) = 2`, `a(3) = 43`, `a(4) = 462`, the first listed terms (allowing the entry `n` as well
would give 1051, 2105, 10057 instead).

The conjecture is stated for `n ≥ 2` (the offset), where `PrimePi(n) ≥ 1`; for composite `n ≥ 4`
we have `PrimePi(n) ≥ 2`, so `a(PrimePi(n))` is a term of the sequence.
-/

namespace OMA.S_oeis_a375157

/-- `a(n)`: the number of pairs of `3 X 3` matrices of base-`n` digits whose product has, in each
position, the base-`n` concatenation of the corresponding entries. -/
def a (n : ℕ) : ℕ :=
  Fintype.card {p : Matrix (Fin 3) (Fin 3) (Fin n) × Matrix (Fin 3) (Fin 3) (Fin n) //
    ∀ i j, ∑ k, ((p.1 i k : ℕ) * (p.2 k j : ℕ)) = n * (p.1 i j : ℕ) + (p.2 i j : ℕ)}

/-- For every `n ≥ 2` that is not prime, `a(n) > a(PrimePi(n))`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → a (Nat.primeCounting n) < a n := by
  sorry

end OMA.S_oeis_a375157
