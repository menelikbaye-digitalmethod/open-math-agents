import Mathlib

/-!
# OEIS A291056: first index at which n appears in A077618

Source: https://oeis.org/A291056
Credit: Sudharsan Rajendiran

A291056(n) is the index `k` of the first appearance of `n` in A077618, or `0` if `n` does not
appear there. Here A077618(k) is the number of occurrences of `k` in A076734, and A076734(m) is the
smallest squarefree number `≥ m` having the same number of prime factors as `m` (counted with
multiplicity). The entry conjectures that all positive integers appear in A077618, so that
`a(n)` is never `0` (for `n ≥ 1`). We state: for every `n ≥ 1` there is `k ≥ 1` such that
exactly `n` positive integers `m` satisfy A076734(m) = k.

Conventions: `Ω(m)` is `(Nat.primeFactorsList m).length`; A076734(m) is the `sInf` of the set of
squarefree `s ≥ m` with `Ω(s) = Ω(m)` (nonempty, e.g. a product of `Ω(m)` distinct large primes).
Since A076734(m) ≥ m, the set counted by A077618(k) lies in `[1, k]`, so `Set.ncard` is its
finite cardinality.
-/

namespace OMA.S_oeis_a291056

/-- A076734(m): smallest squarefree `s ≥ m` with the same number of prime factors as `m`. -/
noncomputable def A076734 (m : ℕ) : ℕ :=
  sInf {s : ℕ | m ≤ s ∧ Squarefree s ∧
    (Nat.primeFactorsList s).length = (Nat.primeFactorsList m).length}

/-- A077618(k): the number of `m ≥ 1` with A076734(m) = k. -/
noncomputable def A077618 (k : ℕ) : ℕ := Set.ncard {m : ℕ | 0 < m ∧ A076734 m = k}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ A077618 k = n := by
  sorry

end OMA.S_oeis_a291056
