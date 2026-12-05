import Mathlib

/-!
# OEIS A053194: under Goldbach, every odd number is a cototient, and `a(n) < (2n-1)^2` for `n > 3`

Source: https://oeis.org/A053194
`a(n)` is the smallest number `k` such that `cototient(k) = 2n - 1`, where
`cototient(k) = k - φ(k)` (A051953). Offset 1, terms 2, 9, 25, 15, 21, 35, 33, 39, 65, 51, ...
The entry states two claims that assume Goldbach's conjecture: "If the Goldbach conjecture holds,
then for all odd numbers InvCot[2s-1] is nonempty" (an unsigned comment in the entry, which is by
Labos Elemer, Mar 02 2000), where `InvCot[m]` is the set of `k` with `cototient(k) = m`; and
`a(n) < (2n-1)^2` for `n > 3`, if the Goldbach conjecture holds (Thomas Ordowski, Oct 07 2016).

Conventions. Goldbach's conjecture is taken in its usual form: every even number greater than 2 is
the sum of two primes, not necessarily distinct. `main` states both claims under this one
hypothesis. The odd numbers are the numbers `2s - 1` with `s ≥ 1`, and `k` ranges over the
positive integers (`cototient(0) = 0` is not odd in any case). `a n` is the `sInf` of the solution
set; the first claim says that this set is nonempty for every `n ≥ 1`, so in `main` `a n` is the
actual least solution. The bound fails for `n ≤ 3` (`a(1) = 2 > 1`, `a(2) = 9`, `a(3) = 25`). The
reasoning behind both claims is that `cototient(pq) = p + q - 1` for distinct primes `p` and `q`,
so a partition `2n = p + q` with `p ≠ q` gives `a(n) ≤ pq < n^2`. Under Goldbach such a partition
exists whenever `n` is composite, since `p = q` forces `p = n`; but the usual form of the
conjecture does not rule out `2n = n + n` being the only partition when `n` is prime. (The form
with two distinct primes for every even number `≥ 8` would give both claims, with `k = 2, 9, 25`
for `2s - 1 = 1, 3, 5`.) This definition reproduces the 56 listed terms.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a053194

/-- The cototient `k - φ(k)` (A051953). -/
def cototient (k : ℕ) : ℕ := k - Nat.totient k

/-- A053194: the least `k ≥ 1` with `cototient k = 2n - 1`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ cototient k = 2 * n - 1}

/-- Goldbach's conjecture: every even number greater than 2 is the sum of two primes. -/
def Goldbach : Prop :=
  ∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q

theorem main :
    Goldbach →
      (∀ s : ℕ, 1 ≤ s → ∃ k : ℕ, 1 ≤ k ∧ cototient k = 2 * s - 1) ∧
        ∀ n : ℕ, 3 < n → a n < (2 * n - 1) ^ 2 := by
  sorry

end OMA.S_oeis_a053194
