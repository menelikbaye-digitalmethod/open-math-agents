import Mathlib

/-!
# OEIS A362889: least novel multiple of the primes below gpf(i*j) missing from i*j

Source: https://oeis.org/A362889
Credit: Sudharsan Rajendiran

A362889: `a(n) = n` for `n ≤ 2`. For `n > 2` let `i = a(n-2)`, `j = a(n-1)`, `q = gpf(i*j) =
prime(s)`, and let `k` be the product of all distinct primes `< q` which do not divide `i*j`. Then
`a(n)` is the least novel multiple of `k` if `k` is not the empty product, and the least novel
multiple of `prime(s+1)` (the least prime `> q`) otherwise. David James Sycamore (May 2023)
conjectures that this sequence is a permutation of the positive integers.

Conventions: offset 1. `gpf x` is the largest element of `x.primeFactors` (`Finset.sup id`); the
empty product is 1, and since `k` is a product of primes, `k = 1` exactly when it is empty. The
least novel multiple of `b` is the least positive multiple of `b` not among the earlier terms.
`terms k` is the list `[a(k+2), ..., a(1)]` (newest first).
-/

namespace OMA.S_oeis_a362889

/-- The greatest prime factor of `x` (0 if `x ≤ 1`). -/
def gpf (x : ℕ) : ℕ := x.primeFactors.sup id

/-- The product of the primes below `gpf x` that do not divide `x`. -/
def missingProd (x : ℕ) : ℕ := ∏ p ∈ (Finset.range (gpf x)).filter (fun p => p.Prime ∧ ¬ p ∣ x), p

/-- The number whose least novel multiple is taken, for `x = i * j`. -/
noncomputable def base (x : ℕ) : ℕ :=
  if missingProd x = 1 then sInf {p : ℕ | p.Prime ∧ gpf x < p} else missingProd x

/-- The next term after the list `l = [a(n-1), a(n-2), ...]` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ base (l.getD 1 0 * l.getD 0 0) ∣ m}

/-- `terms k = [a(k+2), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A362889(n) for `n ≥ 1` (the value at `n = 0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- Conjecture: A362889 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a362889
