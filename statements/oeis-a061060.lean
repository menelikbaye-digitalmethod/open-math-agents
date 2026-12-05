import Mathlib

/-!
# A061060: Write product of first n primes as x*y with x<y and x maximal; sequence gives value of y-x.

Source: https://oeis.org/A061060
Credit: @jsnider3

Formalizes the conjecture of Alain Rocchelli (Nov 13 2023) recorded in A061060:
Limit_{N->oo} (Sum_{n=1..N} log(a(n))) / (Sum_{n=1..N} prime(n)) = 1/e (A068985).

Conventions:
* A061060 has offset 1. `primorial' n` is the product of the first n primes; `Nat.nth Nat.Prime` is
  0-indexed, so prime(i) = `Nat.nth Nat.Prime (i - 1)`.
* x is the largest divisor of the product with x^2 <= product (`central n`), and y = product / x. For
  n >= 1 the product is squarefree and greater than 1, hence not a square, so x < y. This reproduces
  the listed terms 1, 1, 1, 1, 13, 17 for n = 1, ..., 6.
* `log` is the natural logarithm; sums and the limit are in the reals, and 1/e is `Real.exp (-1)`.
-/

namespace OMA.S_oeis_a061060

/-- The product of the first n primes. -/
noncomputable def primorial' (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- The largest divisor x of the product of the first n primes with x^2 <= that product. -/
noncomputable def central (n : ℕ) : ℕ :=
  Nat.findGreatest (fun x => x ∣ primorial' n ∧ x * x ≤ primorial' n) (primorial' n)

/-- A061060 (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := primorial' n / central n - central n

/-- Rocchelli's conjecture recorded in A061060. -/
theorem main : Filter.Tendsto
    (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, Real.log (a n)) /
      (∑ n ∈ Finset.Icc 1 N, (Nat.nth Nat.Prime (n - 1) : ℝ)))
    Filter.atTop (nhds (Real.exp (-1))) := by
  sorry

end OMA.S_oeis_a061060
