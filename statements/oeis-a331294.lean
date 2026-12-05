import Mathlib

/-!
# OEIS A331294: positions of records in A331293

Source: https://oeis.org/A331294
Credit: Sudharsan Rajendiran

A331294(n) (offset 1) is the `n`-th position of a record in A331293, where, with
`h = A061395(n)` (the index of the largest prime factor of `n`, `0` for `n = 1`) and
`u = A108951(n) - A002110(h) * A329348(n)`, A331293(n) = `u / A002110(1 + h)`. Here A108951 is
primorial inflation, A002110(i) is the product of the first `i` primes, and A329348(n) is the least
significant nonzero digit in the primorial base expansion of A108951(n). Antti Karttunen
conjectured that for `n ≥ 9`, `a(n) = A000040(n-4)^2`, i.e. `prime(n-4)^2`.

Conventions: positions start at `1`; `m ≥ 1` is a record position iff `A331293(k) < A331293(m)`
for all `1 ≤ k < m` (so `1` is the first one). `a n` is `Nat.nth` of the record positions at
index `n - 1` (junk `0` if there were fewer than `n` records, so the statement also implies there are
infinitely many). The primorial base digit of `x` at position `i ≥ 0` is
`(x / A002110(i)) mod prime(i+1)`; `prime(i)` (1-indexed) is `Nat.nth Nat.Prime (i - 1)`.
-/

namespace OMA.S_oeis_a331294

/-- A002110(i): the product of the first `i` primes. -/
noncomputable def pr (i : ℕ) : ℕ := ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j

/-- A108951: primorial inflation, multiplicative with `p^e ↦ (p#)^e`. -/
def infl (n : ℕ) : ℕ := n.factorization.prod fun p e => primorial p ^ e

/-- A061395(n): the index of the largest prime factor of `n` (`0` for `n = 1`). -/
def A061395 (n : ℕ) : ℕ := Nat.primeCounting (n.primeFactors.sup id)

/-- The primorial base digit of `x` at position `i`. -/
noncomputable def pdigit (x i : ℕ) : ℕ := x / pr i % Nat.nth Nat.Prime i

/-- A329348(n): the least significant nonzero primorial base digit of A108951(n). -/
noncomputable def A329348 (n : ℕ) : ℕ := pdigit (infl n) (sInf {i | pdigit (infl n) i ≠ 0})

/-- A331293(n) = (A108951(n) - A002110(h) * A329348(n)) / A002110(1 + h), `h = A061395(n)`. -/
noncomputable def A331293 (n : ℕ) : ℕ :=
  (infl n - pr (A061395 n) * A329348 n) / pr (1 + A061395 n)

/-- `m` is a position of a record in A331293. -/
def IsRecord (m : ℕ) : Prop := 1 ≤ m ∧ ∀ k, 1 ≤ k → k < m → A331293 k < A331293 m

/-- A331294(n): the `n`-th record position (1-indexed). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

theorem main : ∀ n : ℕ, 9 ≤ n → a n = Nat.nth Nat.Prime (n - 5) ^ 2 := by
  sorry

end OMA.S_oeis_a331294
