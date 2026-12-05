import Mathlib

/-!
# Longest run of consecutive integers as contiguous sums of a short sequence
The question defines an n-good sequence of length k as a sequence A = (a_1, ..., a_k) such
that every integer m with 1 <= m <= n is the sum of some contiguous block a_i + ... + a_j, and
lets g(k) be the largest n for which an n-good sequence of length k exists. It reports, "as best
I can tell", g(1) = 1, g(2) = 3, g(3) = 6, g(4) = 9.

The question does not say what the entries are; this file takes them to be POSITIVE integers
(natural numbers a_t >= 1), the reading under which the reported values are correct (they are
also confirmed by brute force). The file formalizes exactly these four reported values, stating
that g(k) is the greatest n for which an n-good sequence of length k with positive entries
exists, for k = 1, 2, 3, 4. The questions about computing f(n), g(k) in general or about closed
formulas are NOT formalized.

Source: https://mathoverflow.net/questions/336383

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_336383

/-- `A` is `n`-good: every `m` with `1 ≤ m ≤ n` is the sum of a nonempty contiguous block of `A`. -/
def Good (n : ℕ) (A : List ℕ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ n → ∃ i j, i < j ∧ j ≤ A.length ∧ ((A.drop i).take (j - i)).sum = m

/-- An `n`-good sequence of length `k` with positive entries exists. -/
def Achievable (k n : ℕ) : Prop :=
  ∃ A : List ℕ, A.length = k ∧ (∀ a ∈ A, 0 < a) ∧ Good n A

theorem main :
    IsGreatest {n | Achievable 1 n} 1 ∧ IsGreatest {n | Achievable 2 n} 3 ∧
    IsGreatest {n | Achievable 3 n} 6 ∧ IsGreatest {n | Achievable 4 n} 9 := by sorry

end OMA.S_mo_336383
