import Mathlib

/-!
# A306236: Smallest integer m > n with integer j > m making n^2, m^2, j^2 an arithmetic progression

Source: https://oeis.org/A306236
Offset: 1,1

Conjecture from A306236:
*Conjecture: if gcd(k, a(k)) = 1, then k is a term in A058529.*

Here A058529 (https://oeis.org/A058529) is the sequence of positive integers whose prime factors
are all congruent to +1 or -1 modulo 8 (1, 7, 17, 23, 31, 41, 47, 49, 71, ...).
-/

namespace OMA.S_oeis_a306236

/-- `a306236 n` (OEIS A306236, offset 1): the smallest integer `m > n` for which there exists
an integer `j > m` such that `n ^ 2`, `m ^ 2`, `j ^ 2` form an arithmetic progression
(`n ^ 2 + j ^ 2 = 2 * m ^ 2`). -/
noncomputable def a306236 (n : ℕ) : ℕ :=
  sInf {m : ℕ | n < m ∧ ∃ j : ℕ, m < j ∧ n ^ 2 + j ^ 2 = 2 * m ^ 2}

/-- Membership in OEIS A058529: positive integers whose prime factors are all congruent to
`1` or `7` (`-1`) modulo `8`. -/
def IsInA058529 (k : ℕ) : Prop :=
  0 < k ∧ ∀ p : ℕ, p.Prime → p ∣ k → p % 8 = 1 ∨ p % 8 = 7

theorem main :
    ∀ k : ℕ, 1 ≤ k → Nat.gcd k (a306236 k) = 1 → IsInA058529 k := by
  sorry

end OMA.S_oeis_a306236
