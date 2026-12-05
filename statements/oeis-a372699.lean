import Mathlib

/-!
# OEIS A372699: least novel m with rad(m * a(n-1)) a prescribed primorial

Source: https://oeis.org/A372699
Credit: Sudharsan Rajendiran

A372699 (offset 1): `a(1) = 1`; for `n > 1`, with `j = a(n-1)`, `a(n)` is the least novel `m`
(positive, not among the earlier terms) such that `rad(m j)` equals a target primorial
determined by `j`. Following the precise rule in the comments: if `rad(j)` is the primorial
A002110(k), the target is A002110(k+1); otherwise the target is A002110(pi(q)) with `q = gpf(j)`,
the smallest primorial divisible by `rad(j)`. In both cases the target is the smallest primorial
number that is divisible by `rad(j)` and different from `rad(j)`, which is how we encode it.
The entry conjectures that the sequence is a permutation of the positive integers; we state that
`a` maps `{n | n ≥ 1}` bijectively onto `{m | m ≥ 1}`.

Conventions: `rad n = ∏ p ∈ n.primeFactors, p` (so `rad 1 = 1`); the primorial numbers A002110 are
exactly the values of Mathlib's `primorial` (product of the primes `≤ n`); the terms are kept as a
list, newest first; `a 0 = 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a372699

/-- The squarefree kernel `rad n`, the product of the distinct primes dividing `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The target primorial for previous term `j`: the smallest primorial number divisible by
`rad j` and different from `rad j`. -/
noncomputable def target (j : ℕ) : ℕ :=
  sInf {P : ℕ | (∃ k, P = primorial k) ∧ rad j ∣ P ∧ P ≠ rad j}

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ rad (m * l.headD 0) = target (l.headD 0)}

/-- The first `k + 1` terms of A372699, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A372699(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a372699
