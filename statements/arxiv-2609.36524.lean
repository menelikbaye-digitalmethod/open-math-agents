import Mathlib

/-!
# Integer multisets that are permutation-spectrally integral, one exceptional entry

Source: https://arxiv.org/abs/2609.36524 (Shuming Cheng and Siran Zhang),
Theorem 5.2 and Corollary 5.3.

A multiset S of n² integers is permutation-spectrally integral in dimension n (PSI) if every
n × n integer matrix whose entries are exactly the elements of S has integral spectrum, that is,
all of its complex eigenvalues are integers.

Theorem 5.2: for r ≠ 0 and n ≥ 2, the multiset consisting of n² − 1 copies of r and one entry s
is PSI if and only if, with t = s / r, both (t − (n − 1))² + 4(n − 1) and 4t + n² − 4 are
squares in ℚ.

Corollary 5.3 (nonconstant PSI multisets in infinitely many dimensions): for every odd q ≥ 5,
n = (q² − 5) / 4 and every nonzero integer r, the multiset of n² − 1 copies of r and one entry
(n + 2) r is PSI in dimension n.
-/

open Matrix

namespace OMA.S_arxiv_2609_36524

/-- The multiset of the n² entries of an n × n integer matrix. -/
def entries {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Multiset ℤ :=
  (Finset.univ : Finset (Fin n × Fin n)).val.map (fun p => M p.1 p.2)

/-- Integral spectrum: every complex root of the characteristic polynomial is an integer. -/
def IntegralSpectrum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ z : ℂ, (M.map (Int.cast : ℤ → ℂ)).charpoly.IsRoot z → ∃ k : ℤ, z = k

/-- The multiset S is permutation-spectrally integral in dimension n. -/
def PSI (n : ℕ) (S : Multiset ℤ) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℤ, entries M = S → IntegralSpectrum M

theorem main :
    (∀ (n : ℕ) (r s : ℤ), 2 ≤ n → r ≠ 0 →
      (PSI n (Multiset.replicate (n ^ 2 - 1) r + {s}) ↔
        (IsSquare (((s : ℚ) / r - ((n : ℚ) - 1)) ^ 2 + 4 * ((n : ℚ) - 1)) ∧
          IsSquare (4 * ((s : ℚ) / r) + (n : ℚ) ^ 2 - 4)))) ∧
    (∀ q : ℕ, Odd q → 5 ≤ q → ∀ r : ℤ, r ≠ 0 →
      PSI ((q ^ 2 - 5) / 4)
        (Multiset.replicate (((q ^ 2 - 5) / 4) ^ 2 - 1) r +
          {((((q ^ 2 - 5) / 4 : ℕ) : ℤ) + 2) * r})) := by
  sorry

end OMA.S_arxiv_2609_36524
