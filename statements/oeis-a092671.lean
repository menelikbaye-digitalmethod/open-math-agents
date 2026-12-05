import Mathlib

/-!
# OEIS A092671: a criterion for the largest denominator of an Egyptian fraction for 1

Source: https://oeis.org/A092671
A092671 lists the numbers `n` such that `1 = 1/x_1 + ... + 1/x_k` for some `k` and integers
`0 < x_1 < ... < x_k = n` (offset 1, terms 1, 6, 12, 15, 18, 20, 24, 28, 30, 33, ...).
Conjecture (Jon E. Schoenfield, Apr 06 2014, verified through `n = 2*10^5`): for any `n > 1`, let
`P` be the largest divisor of `n` that is either a prime `p` or a prime power `p^e` (`e > 1`), and
let `m = n/P`. Then `n` is in the sequence iff `p` is a factor of the numerator of a sum
`1/m + 1/x_1 + ... + 1/x_i`, where `x_1, ..., x_i` are distinct integers `< m`.

Conventions. A term is given by the set `S` of the `x_j`: a finite set of positive integers with
largest element `n` and reciprocal sum `1` (the set `A` of Erdős Problem 292). `P = p^e`, with
`p` prime and `e ≥ 1`, is the largest prime power dividing `n`; it is a hypothesis of `main`,
and for `n > 1` it exists and determines `p` and `e`. The `x_j` are positive, `1 ≤ x_j < m`, and
`i = 0` is allowed (the sum `1/m` has numerator `1`, so it never qualifies). The numerator is that
of the sum in lowest terms (`Rat.num`). The criterion reproduces the listed terms for
`2 ≤ n ≤ 145`, and the definition of the sequence reproduces them for `n ≤ 53` (exhaustive
search).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a092671

/-- `n` is a term of A092671: some finite set of positive integers with largest element `n` has
reciprocal sum `1`. -/
def InA092671 (n : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ n ∈ S ∧ ∑ x ∈ S, (1 / (x : ℚ)) = 1

theorem main :
    ∀ n : ℕ, 1 < n → ∀ p e : ℕ, p.Prime → 0 < e →
      IsGreatest {d : ℕ | d ∣ n ∧ IsPrimePow d} (p ^ e) →
      (InA092671 n ↔
        ∃ T ⊆ Finset.Ico 1 (n / p ^ e),
          (p : ℤ) ∣ (1 / ((n / p ^ e : ℕ) : ℚ) + ∑ x ∈ T, (1 / (x : ℚ))).num) := by
  sorry

end OMA.S_oeis_a092671
