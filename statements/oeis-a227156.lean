import Mathlib

/-!
# OEIS A227156: n as a square plus half of a term of A008407

Source: https://oeis.org/A227156
Credit: Sudharsan Rajendiran

A008407(k) is the minimal difference `s(k)` between the beginning and the end of `k` consecutive
large primes permitted by divisibility considerations, i.e. the minimal diameter of an admissible
`k`-tuple. A227156(n) is the number of ways to write `n` as `x^2 + s(k)/2`. The entry (Zhi-Wei Sun)
conjectures:
1. `a(n) > 0` for all `n ≥ 1` except `n = 23`;
2. every positive integer can be written as a triangular number plus half of a term of A008407;
3. every integer `n > 4` can be written as `x + y` with `x, y > 0` and `x * y` a term of A008407.
We state the three parts as a conjunction (part 1 as: a representation exists iff `n ≠ 23`).

Conventions: a finite set `H` of integers is admissible if for every prime `p` some residue class
mod `p` contains no element of `H`; `s(k)` is the least `d` such that some admissible `H` with `k`
elements has all differences at most `d` (so `s(1) = 0`, `s(2) = 2`, `s(3) = 6`). Matching the data
of A227156, the terms used in parts 1 and 2 are `s(k)` with `k ≥ 2` (the term `s(1) = 0` is not
used), with `x ≥ 0` and triangular numbers `t (t + 1) / 2`, `t ≥ 0`.
-/

namespace OMA.S_oeis_a227156

/-- `H` is admissible: it misses some residue class modulo every prime. -/
def Admissible (H : Finset ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℤ, ∀ h ∈ H, ¬ ((p : ℤ) ∣ h - r)

/-- A008407(k): the minimal diameter of an admissible `k`-tuple. -/
noncomputable def s (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧ ∀ x ∈ H, ∀ y ∈ H, x - y ≤ d}

theorem main :
    (∀ n : ℕ, 1 ≤ n → ((∃ x k : ℕ, 2 ≤ k ∧ x ^ 2 + s k / 2 = n) ↔ n ≠ 23)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ t k : ℕ, 2 ≤ k ∧ t * (t + 1) / 2 + s k / 2 = n) ∧
    (∀ n : ℕ, 4 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ ∃ k : ℕ, x * y = s k) := by
  sorry

end OMA.S_oeis_a227156
