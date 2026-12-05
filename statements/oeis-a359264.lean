import Mathlib

/-!
# OEIS A359264: first differences of A359263

Source: https://oeis.org/A359264
Credit: Sudharsan Rajendiran

A359263(n) (offset 0) is the number of compositions of `n` into three parts (ordered triples of
natural numbers, zero allowed) using only natural numbers not in A007283, i.e. not of the form
`3 * 2^k`. A359264(n) (offset 0) is `A359263(n+1) - A359263(n)`. The entry states that the values
of this sequence are positive (refuting a 2002 conjecture of Dombi). We state: for every `n`,
`0 < a n` (as an integer).

Conventions: `allowed x` means `x ≠ 3 * 2^k` for all `k`; `c n` counts triples
`(x, y, z) ∈ [0, n]^3` with `x + y + z = n` and all three entries allowed; `a n = c (n+1) - c n`
computed in `ℤ`.
-/

namespace OMA.S_oeis_a359264

/-- `x` is not a term of A007283, i.e. not of the form `3 * 2^k`. -/
def allowed (x : ℕ) : Prop := ∀ k : ℕ, x ≠ 3 * 2 ^ k

/-- A359263(n): the number of compositions of `n` into three parts (zero allowed), all parts
not of the form `3 * 2^k`. -/
noncomputable def c (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun t => t.1 + t.2.1 + t.2.2 = n ∧ allowed t.1 ∧ allowed t.2.1 ∧ allowed t.2.2).card

/-- A359264(n) = A359263(n+1) - A359263(n). -/
noncomputable def a (n : ℕ) : ℤ := (c (n + 1) : ℤ) - c n

theorem main : ∀ n : ℕ, 0 < a n := by
  sorry

end OMA.S_oeis_a359264
