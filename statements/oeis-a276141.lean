import Mathlib

/-!
# OEIS A276141: least larger prime q with 2p + q prime; all starting primes merge

Source: https://oeis.org/A276141
Credit: Sudharsan Rajendiran

A276141 is defined by `a(1) = 2`; thereafter `a(n)` is the least prime `> a(n-1)` such that
`2 a(n-1) + a(n)` is a prime (offset 1). Zak Seidov conjectured (Aug 06 2023) that starting with any
other prime, the sequence (built by the same rule) will eventually merge with this one. We state:
for every prime `p`, the sequence `s_p` started at `p` and the sequence `s_2` (which is A276141, with
`s_2 i = a(i+1)`) have a common term, reached while both sequences are still well defined. Since the
rule is deterministic, a common term means the two sequences coincide from then on.

Conventions: `next x` is the least prime `q > x` with `2x + q` prime, taken as `sInf`; if no such
`q` existed, `sInf` would give `0`. To rule out spurious merges through this junk value, the
statement requires all terms of both sequences up to the common term to be nonzero (i.e. every step
used so far really found a prime).
-/

namespace OMA.S_oeis_a276141

/-- The least prime `q > x` such that `2x + q` is prime (`0` if there is none). -/
noncomputable def next (x : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ x < q ∧ (2 * x + q).Prime}

/-- The sequence started at `p`: `s p 0 = p`, `s p (i+1) = next (s p i)`. -/
noncomputable def s (p : ℕ) (i : ℕ) : ℕ := next^[i] p

/-- Conjecture: for every prime `p`, the sequence started at `p` eventually merges with A276141
(the sequence started at `2`). -/
theorem main :
    ∀ p : ℕ, p.Prime → ∃ i j : ℕ, s p i = s 2 j ∧
      (∀ k ≤ i, s p k ≠ 0) ∧ (∀ k ≤ j, s 2 k ≠ 0) := by
  sorry

end OMA.S_oeis_a276141
