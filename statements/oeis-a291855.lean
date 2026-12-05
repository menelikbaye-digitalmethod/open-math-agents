import Mathlib

/-!
# OEIS A291855: numbers k such that gpf(2^k - 1) - 1 is not divisible by k

Source: https://oeis.org/A291855
Credit: Sudharsan Rajendiran

A291855 lists the numbers `k` such that `gpf(2^k - 1) - 1` is not divisible by `k`, where `gpf` is
the greatest prime factor. A001153 lists the degrees of primitive irreducible trinomials: the `n`
such that `2^n - 1` is a Mersenne prime and `x^n + x^j + 1` is a primitive irreducible polynomial over
`GF(2)` for some `0 < j < n` (2, 3, 5, 7, 17, 31, 89, ...). Thomas Ordowski conjectured (Sep 2017)
that `4 * A001153(m)` for `m > 3` is a subsequence of A291855. We state: for every `n` in A001153 with
`n ≥ 7` (that is, `m > 3`, the first three terms being 2, 3, 5), `4n` is a term of A291855.

Conventions: when `2^n - 1` is prime, the multiplicative group of `GF(2^n)` has prime order, so every
irreducible polynomial of degree `n` over `GF(2)` other than `x` is primitive; hence membership in
A001153 is stated with `Irreducible` over `ZMod 2`. `k ≥ 1` and the divisibility is in `ℕ`
(`gpf(2^k - 1) ≥ 2` for `k ≥ 2`).
-/

namespace OMA.S_oeis_a291855

/-- The greatest prime factor of `x`. -/
def gpf (x : ℕ) : ℕ := x.primeFactors.sup id

/-- `k` is a term of A291855. -/
def IsTerm (k : ℕ) : Prop := 1 ≤ k ∧ ¬ k ∣ gpf (2 ^ k - 1) - 1

open Polynomial in
/-- `n` is a term of A001153. -/
def IsA001153 (n : ℕ) : Prop :=
  (2 ^ n - 1).Prime ∧ ∃ j : ℕ, 0 < j ∧ j < n ∧ Irreducible (X ^ n + X ^ j + 1 : Polynomial (ZMod 2))

theorem main : ∀ n : ℕ, IsA001153 n → 7 ≤ n → IsTerm (4 * n) := by
  sorry

end OMA.S_oeis_a291855
