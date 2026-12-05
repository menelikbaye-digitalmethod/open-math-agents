import Mathlib

/-!
# A174221: the PrimeLatz map

Source: https://oeis.org/A174221
Credit: @jarrettbranch

A174221 is `a(n) = n/2` if `n` is even, otherwise `n` plus the next three primes `> n`:
`0, 11, 1, 26, 2, 36, 3, 48, ...` (offset 0). The entry records: *Related to the PrimeLatz
conjecture, which states that if this map k -> a(k) is iterated, starting at any n >= 0, then the
trajectory will eventually enter a loop.*

Conventions:
* `nextPrime m` is the least prime `> m`. The next three primes `> n` are `p₁ = nextPrime n`,
  `p₂ = nextPrime p₁` and `p₃ = nextPrime p₂`. Primes are unbounded, so `sInf` is the actual
  minimum.
* "Eventually enters a loop" means the trajectory is eventually periodic: two distinct iterates
  coincide.
-/

namespace OMA.S_oeis_a174221

/-- The least prime greater than `m`. -/
noncomputable def nextPrime (m : ℕ) : ℕ := sInf {p | m < p ∧ p.Prime}

/-- The PrimeLatz map: `n / 2` for even `n`, otherwise `n` plus the next three primes `> n`. -/
noncomputable def primeLatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2
  else n + nextPrime n + nextPrime (nextPrime n) + nextPrime (nextPrime (nextPrime n))

/-- The PrimeLatz conjecture (OEIS A174221): every trajectory eventually enters a loop. -/
theorem main : ∀ n : ℕ, ∃ i j : ℕ, i < j ∧ primeLatz^[i] n = primeLatz^[j] n := by
  sorry

end OMA.S_oeis_a174221
