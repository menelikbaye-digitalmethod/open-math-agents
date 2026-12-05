import Mathlib

/-!
# OEIS A280443: a(n) = A280442(n)/A223067(n)

Source: https://oeis.org/A280443
Credit: Sudharsan Rajendiran

Let `E(k)` be the signed Euler numbers (`E(0) = 1`, `∑_{k=0}^{n} C(2n,2k) E(k) = 0` for `n ≥ 1`;
here `E k` stands for euler(2k)), let `S = ∑_{k≥1} (-1)^k E(k) x^k / (2k)` and let
`c(n) = [x^n] exp(S)`. Then A280442(n) is the numerator of `c(n)`, A223067(n) is the numerator of
`c(n)/(2n)!`, and A280443(n) = A280442(n)/A223067(n) (offset 0; data 1, 1, 1, 1, 1, 1, 1, 11, 1, ...).
Johannes W. Meijer and Joseph Abate conjectured (2017) that the sequence does not have `a(n) = 1`
after some point. We state: there is `N` with `a(n) ≠ 1` for all `n ≥ N`.

Conventions: `exp(S)` is encoded by its defining recurrence `E' = S' E` with constant term 1, i.e.
`c(0) = 1` and `n c(n) = ∑_{k=1}^{n} k s(k) c(n-k)` for `n ≥ 1`, where `s(k)` is the `k`-th
coefficient of `S` (the `k = 0` term of the OEIS sum is `0`, as in the data). The Euler numbers and
`c` are given as arbitrary rational sequences satisfying these recurrences, which determine them
uniquely. The quotient is integer division of numerators, which is exact.
-/

namespace OMA.S_oeis_a280443

/-- A280443(n) computed from `c(n) = [x^n] exp(S)`: numerator of `c(n)` divided by the numerator
of `c(n)/(2n)!`. -/
def a (c : ℕ → ℚ) (n : ℕ) : ℤ :=
  (c n).num / (c n / (Nat.factorial (2 * n) : ℚ)).num

/-- Conjecture: `a(n) = 1` only for finitely many `n`. -/
theorem main :
    ∀ E c : ℕ → ℚ, E 0 = 1 →
      (∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0) →
      c 0 = 1 →
      (∀ n : ℕ, 1 ≤ n →
        (n : ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
          (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k)) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a c n ≠ 1 := by
  sorry

end OMA.S_oeis_a280443
