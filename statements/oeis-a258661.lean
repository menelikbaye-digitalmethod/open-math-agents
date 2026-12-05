import Mathlib

/-!
# OEIS A258661: four consecutive numbers none of the form p^2 + q

Source: https://oeis.org/A258661
Credit: Sudharsan Rajendiran

A258661 lists the positive integers `m` such that none of the four consecutive numbers
`m, m+1, m+2, m+3` can be written as `p^2 + q` with `p` and `q` both prime: 1, 2, 1009, 3598, ...
Zhi-Wei Sun conjectured that any term not among 1, 2, 1009, 15051, 15052, 21772 has the form
`36k^2 - 2` or the form `36k^2 - 3`, where `k` is a positive integer. We state this conjecture.

Conventions: `Rep n` means `n = p^2 + q` for some primes `p, q`. Since `36k^2 ≥ 36`, the forms are
written without truncation as `m + 2 = 36k^2` and `m + 3 = 36k^2`.
-/

namespace OMA.S_oeis_a258661

/-- `n` is of the form `p^2 + q` with `p` and `q` prime. -/
def Rep (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p ^ 2 + q

/-- `m` is a term of A258661. -/
def InSeq (m : ℕ) : Prop :=
  0 < m ∧ ¬ Rep m ∧ ¬ Rep (m + 1) ∧ ¬ Rep (m + 2) ∧ ¬ Rep (m + 3)

theorem main : ∀ m : ℕ, InSeq m → m ∉ ({1, 2, 1009, 15051, 15052, 21772} : Finset ℕ) →
    ∃ k : ℕ, 0 < k ∧ (m + 2 = 36 * k ^ 2 ∨ m + 3 = 36 * k ^ 2) := by
  sorry

end OMA.S_oeis_a258661
