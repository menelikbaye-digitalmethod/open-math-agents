import Mathlib

/-!
# OEIS A178815: first base of a nonzero Fermat quotient mod the n-th prime

Source: https://oeis.org/A178815
Credit: Sudharsan Rajendiran

A178815(n) is the first number `m` coprime to `p = p_n` (the n-th prime) such that `p` does not divide
the Fermat quotient `q_p(m) = (m^(p-1) - 1)/p`, i.e. such that `m^(p-1)` is not `1` modulo `p^2`.
It is conjectured (see Section 1.1 of Ostafe and Shparlinski, 2010) that `a(n) = 3` whenever `p_n` is a
Wieferich prime, i.e. whenever `p_n^2` divides `2^(p_n - 1) - 1`.

Conventions: offset 1, `p_n = Nat.nth Nat.Prime (n - 1)`; `m` ranges over positive integers (for
`m = 1` the Fermat quotient is `0`, so `m = 1` never qualifies); the set is nonempty (e.g. `m = p + 1`
qualifies), so `sInf` is its least element.
-/

namespace OMA.S_oeis_a178815

/-- The n-th prime (offset 1). -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A178815(n): the least positive `m` coprime to `p_n` with `p_n^2` not dividing `m^(p_n - 1) - 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ Nat.Coprime m (p n) ∧ ¬ (p n) ^ 2 ∣ m ^ (p n - 1) - 1}

theorem main : ∀ n : ℕ, 1 ≤ n → (p n) ^ 2 ∣ 2 ^ (p n - 1) - 1 → a n = 3 := by
  sorry

end OMA.S_oeis_a178815
