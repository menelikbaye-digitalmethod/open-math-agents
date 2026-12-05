import Mathlib

/-!
# A198060: array A(m,n) = ∑_{k=0}^n ∑_{j=0}^m ∑_{i=0}^m (-1)^(j+i) C(i,j) C(n,k)^(m+1) (n+1)^j (k+1)^(-j)

Source: https://oeis.org/A198060
Credit: @Ciphore

Formalizes Peter Bala's conjectures of 22 Apr 2022, as stated in the entry's comments:

1. the `m`-th row entries satisfy the Gauss congruences
   `T(m, n*p^r - 1) ≡ T(m, n*p^(r-1) - 1) (mod p^r)` for primes `p ≥ 3` and positive `n, r`;
2. for `m` even, `T(m, p^r - 1) ≡ 2^(p^r - 1) (mod p^2)` for primes `p ≥ 3` and positive `r`;
3. for `m` odd, the supercongruences
   `T(m, n*p^r - 1) ≡ T(m, n*p^(r-1) - 1) (mod p^(3r))` for primes `p ≥ 5` and positive `n, r`.
   (The entry prints `n*p*(r-1)` in part 3, read as `n*p^(r-1)` by parallelism with part 1.)

Conventions: the defining sum has the rational factor `(k+1)^(-j)`, so `T` is defined over `ℚ`;
the array entries are integers in the entry's data. Each congruence is stated as the difference
being the modulus times an integer, the standard reading of `u ≡ v (mod m)` for integer-valued
terms (the same encoding as the merged statement `statements/oeis-a362730.lean`).
-/

namespace OMA.S_oeis_a198060

/-- The array `T(m, n) = ∑_{k=0}^n ∑_{j=0}^m ∑_{i=0}^m (-1)^(j+i) C(i,j) C(n,k)^(m+1)
(n+1)^j / (k+1)^j`, integer-valued in the entry's data. -/
def T (m n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1),
    (-1 : ℚ) ^ (j + i) * (i.choose j : ℚ) * (n.choose k : ℚ) ^ (m + 1) *
      (n + 1 : ℚ) ^ j / (k + 1 : ℚ) ^ j

/-- Bala's conjectures: the Gauss congruences for every row, the `2^(p^r - 1)` congruence
for even rows, and the supercongruences for odd rows. -/
theorem main :
    (∀ m p n r : ℕ, p.Prime → 3 ≤ p → 1 ≤ n → 1 ≤ r →
      ∃ z : ℤ, T m (n * p ^ r - 1) - T m (n * p ^ (r - 1) - 1) = (z : ℚ) * (p : ℚ) ^ r) ∧
    (∀ m p r : ℕ, Even m → p.Prime → 3 ≤ p → 1 ≤ r →
      ∃ z : ℤ, T m (p ^ r - 1) - 2 ^ (p ^ r - 1) = (z : ℚ) * (p : ℚ) ^ 2) ∧
    (∀ m p n r : ℕ, Odd m → p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
      ∃ z : ℤ, T m (n * p ^ r - 1) - T m (n * p ^ (r - 1) - 1) = (z : ℚ) * (p : ℚ) ^ (3 * r)) := by
  sorry

end OMA.S_oeis_a198060
