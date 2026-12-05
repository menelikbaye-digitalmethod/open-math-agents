import Mathlib

/-!
# A133835: Coalescence of greedy prime sequences sharing two decimal digits

Source: https://oeis.org/A133835

Slowest increasing sequence of primes such that two neighbor terms share at least
two digits (counted with multiplicity). The listed sequence starts at 11; the entry
also lists the sequences for the other two-digit prime seeds. An admissible seed is
a prime with at least two decimal digits. Conjecture (Zak Seidov, Sep 26 2007): for
any initial seed, the sequence eventually merges with the first one, possibly at a
different index.
-/

namespace OMA.S_oeis_a133835

/-- Count the intersection of the two decimal digit multisets. -/
def commonDigitCount (p q : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 10, min ((Nat.digits 10 p).count d) ((Nat.digits 10 q).count d)

/-- The least larger prime that shares at least two decimal digits with `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ :=
  sInf {q : ℕ | p < q ∧ q.Prime ∧ 2 ≤ commonDigitCount p q}

noncomputable def term (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | n + 1 => nextPrime (term seed n)

theorem main :
    ∀ seed : ℕ, seed.Prime → 10 ≤ seed →
      ∃ i j : ℕ, (term seed i).Prime ∧ term seed i = term 11 j := by
  sorry

end OMA.S_oeis_a133835
