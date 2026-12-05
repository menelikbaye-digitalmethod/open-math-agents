import Mathlib

/-!
# OEIS A256368: smallest prime factor of gcd(A098550(n), A098550(n+2))

Source: https://oeis.org/A256368
Credit: Sudharsan Rajendiran

A098550 is the Yellowstone permutation: `Y(n) = n` for `n ≤ 3`, otherwise the smallest number not
occurring earlier having at least one common factor with `Y(n-2)` but none with `Y(n-1)`.
A256368(n), `n ≥ 2`, is the smallest prime factor of `gcd(Y(n), Y(n+2))` (this gcd is `> 1` by
the definition of `Y`). The entry conjectures that the sequence contains all primes and that
their first appearances are in natural order.

Conventions: `Y` is built greedily as a list `[1, 2, 3, ...]` in index order (offset 1); the
smallest prime factor is `Nat.minFac`. The conjecture is stated as: every prime `p` equals
`c n` for some `n ≥ 2`, and whenever `c n = q` is prime and `p < q` is prime, `p` already occurs
as some `c m` with `2 ≤ m < n`.
-/

namespace OMA.S_oeis_a256368

/-- The next term of the Yellowstone sequence after the prefix `L` (in index order). -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd (L.getLastD 0) m = 1 ∧
    1 < Nat.gcd (L.dropLast.getLastD 0) m}

/-- The first `k + 3` terms of the Yellowstone permutation. -/
noncomputable def yList : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | k + 1 => yList k ++ [next (yList k)]

/-- A098550(n), offset 1. -/
noncomputable def Y (n : ℕ) : ℕ := (yList n).getD (n - 1) 0

/-- A256368(n), `n ≥ 2`. -/
noncomputable def c (n : ℕ) : ℕ := Nat.minFac (Nat.gcd (Y n) (Y (n + 2)))

theorem main :
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, 2 ≤ n ∧ c n = p) ∧
    (∀ p q n : ℕ, p.Prime → q.Prime → p < q → 2 ≤ n → c n = q →
      ∃ m : ℕ, 2 ≤ m ∧ m < n ∧ c m = p) := by
  sorry

end OMA.S_oeis_a256368
