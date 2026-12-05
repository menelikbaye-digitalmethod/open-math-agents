import Mathlib

/-!
# OEIS A192823: 5-Ramanujan primes

Source: https://oeis.org/A192823
Credit: Sudharsan Rajendiran

A192823(n) (n >= 1) is the least `m` such that the interval `(x/2, x]` contains at least `n`
4-Ramanujan primes (A192822) for every `x >= m` (so the property fails at `x = a(n) - 1`).
T. D. Noe conjectured (Aug 2011) that `primepi(a(n)) < 50*n` for large `n`.

Conventions: the levels are built iteratively. Level 0 is the set of primes. Given a set `S`, the
`k`-th element of the next level (`k >= 1`) is the least `m` such that `(x/2, x]` contains at least
`k` elements of `S` for every `x >= m`. Level 1 is the Ramanujan primes (A104272), level 2 the
2-Ramanujan primes (A192820), level 3 A192821, level 4 the 4-Ramanujan primes (A192822), and level 5
is A192823. As in A192820, it suffices to quantify over natural `x`, with `x / 2` the floor
division. We state the conjecture with the existence of `a(n)` made explicit: for all large `n`
the set of valid thresholds has a least element `m` (this is `a(n)`), and `primepi m < 50 * n`.
-/

namespace OMA.S_oeis_a192823

open Classical in
/-- The number of elements of `S` in the interval `(x/2, x]`. -/
noncomputable def halfCount (S : Set ℕ) (x : ℕ) : ℕ :=
  ((Finset.Ioc (x / 2) x).filter (fun p => p ∈ S)).card

/-- The thresholds `m` such that `(x/2, x]` holds at least `n` elements of `S` for all `x >= m`. -/
def Thresholds (S : Set ℕ) (n : ℕ) : Set ℕ := {m : ℕ | ∀ x, m ≤ x → n ≤ halfCount S x}

/-- The next level: the least thresholds `sInf (Thresholds S k)` for `k >= 1`. -/
def nextLevel (S : Set ℕ) : Set ℕ := {p : ℕ | ∃ k, 1 ≤ k ∧ sInf (Thresholds S k) = p}

/-- Level `j` Ramanujan primes: level 0 is the primes, level 1 the Ramanujan primes, level 4 the
4-Ramanujan primes (A192822). -/
def level : ℕ → Set ℕ
  | 0 => {p : ℕ | p.Prime}
  | j + 1 => nextLevel (level j)

/-- Conjecture: for all large `n`, A192823(n) (the least threshold for `n` 4-Ramanujan primes)
exists and satisfies `primepi(a(n)) < 50 * n`. -/
theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ m : ℕ, IsLeast (Thresholds (level 4) n) m ∧ Nat.primeCounting m < 50 * n := by
  sorry

end OMA.S_oeis_a192823
