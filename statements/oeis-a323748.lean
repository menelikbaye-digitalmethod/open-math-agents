import Mathlib

/-!
# OEIS A323748: prime powers among the Zsigmondy numbers Zs(k, n, 1)

Source: https://oeis.org/A323748
Credit: Sudharsan Rajendiran

A323748 is the square array `T(n, k) = Zs(k, n, 1)`, the greatest divisor of `n^k - 1` that is
coprime to `n^m - 1` for all positive integers `m < k` (`n ≥ 2`, `k ≥ 1`). The entry (Jianing Song)
notes many squares of primes in the third, fourth and sixth columns, and conjectures that all other
prime powers with exponent `≥ 2` in the table, excluding the first two columns, are
`T(3,5) = 121 = 11^2`, `T(18,3) = T(19,6) = 343 = 7^3` and `T(239,4) = 28561 = 13^4`.

Conventions: `T n k` is defined literally as the greatest such divisor, via `Nat.findGreatest`
below `n^k - 1`. The conjecture is stated as: if `n ≥ 2`, `k ≥ 3`, `T n k = p^e` with `p` prime and
`e ≥ 2`, and it is not the case that `k ∈ {3, 4, 6}` with `e = 2`, then `(n, k)` is one of
`(3, 5)`, `(18, 3)`, `(19, 6)`, `(239, 4)`.
-/

namespace OMA.S_oeis_a323748

/-- `T(n, k) = Zs(k, n, 1)`: the greatest divisor of `n^k - 1` coprime to `n^m - 1` for all
`1 ≤ m < k`. -/
def T (n k : ℕ) : ℕ :=
  Nat.findGreatest
    (fun d => d ∣ n ^ k - 1 ∧ ∀ m ∈ Finset.Ico 1 k, Nat.Coprime d (n ^ m - 1)) (n ^ k - 1)

/-- Conjecture: the only prime powers with exponent at least 2 in columns `k ≥ 3`, apart from
squares of primes in columns 3, 4 and 6, are `T(3,5)`, `T(18,3)`, `T(19,6)` and `T(239,4)`. -/
theorem main : ∀ n k p e : ℕ, 2 ≤ n → 3 ≤ k → p.Prime → 2 ≤ e → T n k = p ^ e →
    ¬ ((k = 3 ∨ k = 4 ∨ k = 6) ∧ e = 2) →
    (n, k) ∈ ({(3, 5), (18, 3), (19, 6), (239, 4)} : Finset (ℕ × ℕ)) := by
  sorry

end OMA.S_oeis_a323748
