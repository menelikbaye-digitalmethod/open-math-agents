import Mathlib

/-!
# OEIS A370503: equal sopfr and Omega of the difference and the sum of adjacent terms

Source: https://oeis.org/A370503
Credit: Sudharsan Rajendiran

A370503 (offset 1): `a(1) = 1`; for `n > 1`, `a(n)` is the smallest unused positive number such
that `sopfr(|a(n) - a(n-1)|) = sopfr(a(n) + a(n-1))` and
`Omega(|a(n) - a(n-1)|) = Omega(a(n) + a(n-1))`, where `sopfr(k)` is the sum of the primes dividing
`k` with repetition and `Omega(k)` is the number of prime factors with repetition.
Data: 1, 13735, 600, 987, 147, 8517, 1938, 6551, 1086, 384, ...
Scott R. Shannon (Feb 2024) conjectures that the sequence is a permutation of the positive
integers.

Formalization conventions: `sopfr k = k.primeFactorsList.sum` and
`Omega k = k.primeFactorsList.length`; `|x - y|` is `Nat.dist x y` (never `0`, since `x` is
unused). `terms k = [a(k+1), ..., a(1)]` newest first, `next l` is the `sInf` of the admissible
unused positive numbers, and `a 0 = 0` is a junk value. If some term failed to exist, `sInf`
would give `0` and the stated bijectivity onto `{1, 2, ...}` would fail, so the statement also
asserts that every term is defined.
-/

namespace OMA.S_oeis_a370503

/-- `sopfr k`: the sum of the prime factors of `k` with repetition. -/
def sopfr (k : ℕ) : ℕ := k.primeFactorsList.sum

/-- `Omega k`: the number of prime factors of `k` with repetition. -/
def Omega (k : ℕ) : ℕ := k.primeFactorsList.length

/-- The next term after the list `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ x ∉ l ∧
    sopfr (Nat.dist x (l.headD 0)) = sopfr (x + l.headD 0) ∧
    Omega (Nat.dist x (l.headD 0)) = Omega (x + l.headD 0)}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A370503(n) for `n ≥ 1` (with junk value `a 0 = 0`). -/
noncomputable def a (n : ℕ) : ℕ := if n = 0 then 0 else (terms (n - 1)).headD 0

theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a370503
