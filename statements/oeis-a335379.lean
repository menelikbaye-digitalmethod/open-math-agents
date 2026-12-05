import Mathlib

/-!
# OEIS A335379: Mersenne irreducible binary polynomials M with omega(Phi_7(M)) odd

Source: https://oeis.org/A335379
Credit: Sudharsan Rajendiran

A335379(n), n >= 2, is the number of Mersenne prime (irreducible) polynomials
`M = x^k (x+1)^(n-k) + 1` of degree `n` in `GF(2)[x]`, with `1 <= k <= n-1`, such that
`Phi_7(M) = 1 + M + ... + M^6` has an odd number of distinct irreducible divisors. The entry
remarks that it is surprising that `a(n)` is so small: conjecturally it is always 1 or 2.

Formalization conventions: the listed data contain many zeros, so we read the remark as saying
that every nonzero term is 1 or 2, i.e. `a(n) <= 2` for all `n >= 2`. `omega(P)` is the number
of distinct monic irreducible factors of `P`, i.e. the cardinality of the underlying set of
`normalizedFactors P`. We checked in Python (sympy over GF(2)) that this definition reproduces
the data for `n = 2..22`.
-/

namespace OMA.S_oeis_a335379

open Polynomial

/-- The Mersenne-type polynomial `x^k (x+1)^(n-k) + 1` over `GF(2)`. -/
noncomputable def M (n k : ℕ) : (ZMod 2)[X] := X ^ k * (X + 1) ^ (n - k) + 1

/-- `Phi_7(P) = 1 + P + P^2 + ... + P^6`. -/
noncomputable def phi7 (P : (ZMod 2)[X]) : (ZMod 2)[X] := ∑ i ∈ Finset.range 7, P ^ i

/-- The number of distinct monic irreducible factors of `P`. -/
noncomputable def omega (P : (ZMod 2)[X]) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors P).toFinset.card

open Classical in
/-- A335379(n): the number of `k` in `1..n-1` with `M n k` irreducible and `omega (phi7 (M n k))`
odd. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n - 1)).filter
    (fun k => Irreducible (M n k) ∧ Odd (omega (phi7 (M n k))))).card

/-- Conjecture: every term of A335379 is at most 2 (nonzero terms are 1 or 2). -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n ≤ 2 := by
  sorry

end OMA.S_oeis_a335379
