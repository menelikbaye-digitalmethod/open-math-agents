import Mathlib

/-!
# A343881: least m > k with k^x * m^y = c^n for some positive c, x < n, y < n

Source: https://oeis.org/A343881
Author of the entry: Peter Kagey, May 02 2021.

Conjecture (from the entry): "Conjecture: T(p,k) = A064549(k) for fixed k > 1 and
sufficiently large p."

Formalization notes.
* The table is indexed by n >= 2 and k >= 1. `IsGood n k m` says that k^x * m^y = c^n for
  some positive integers c, x, y with x < n and y < n, exactly as in the %N line.
* `T n k` is the least integer m > k with `IsGood n k m`, written as `sInf` of that set.
* A064549(k) = k * Product_{primes q | k} q, written with `Nat.primeFactors`.
* In the conjecture p ranges over primes. "For fixed k > 1 and sufficiently large p" is read
  as: for every k > 1 there is a bound P such that T(p,k) = A064549(k) for every prime p >= P.
-/

namespace OMA.S_oeis_a343881

/-- k^x * m^y = c^n for some positive integers c, x, y with x < n and y < n. -/
def IsGood (n k m : ℕ) : Prop :=
  ∃ c x y : ℕ, 0 < c ∧ 0 < x ∧ 0 < y ∧ x < n ∧ y < n ∧ k ^ x * m ^ y = c ^ n

/-- A343881: T(n,k), the least integer m > k with `IsGood n k m`. -/
noncomputable def T (n k : ℕ) : ℕ := sInf {m : ℕ | k < m ∧ IsGood n k m}

/-- A064549(k) = k * Product_{primes q | k} q. -/
def a064549 (k : ℕ) : ℕ := k * ∏ q ∈ k.primeFactors, q

theorem main : ∀ k : ℕ, 1 < k → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p → T p k = a064549 k := by
  sorry

end OMA.S_oeis_a343881
