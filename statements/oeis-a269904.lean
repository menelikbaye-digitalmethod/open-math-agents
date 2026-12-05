import Mathlib

/-!
# OEIS A269904: smallest magic sum of an n X n magic square of primes in arithmetic progression

Source: https://oeis.org/A269904
Credit: Sudharsan Rajendiran

A269904(n) is the smallest magic sum of an `n × n` magic square filled with `n^2` primes forming an
arithmetic progression, or `0` if no such magic square exists (data: 2, 0, 3117, 504182416).
The entry (Arkadiusz Wesolowski, Mar 2016) states that `a(n) > 0` for every `n ≥ 3` under Dickson's
conjecture. We state the unconditional claim `∀ n ≥ 3, 0 < a n`.

Conventions: a magic square with magic sum `s` is `M : Fin n → Fin n → ℕ` all of whose rows, columns
and both main diagonals sum to `s`. It is filled with primes in arithmetic progression if there are
`p d` with `0 < d`, all `p + k * d` (`k < n^2`) prime, and the set of entries of `M` equal to
`{p + k * d | k < n^2}`; since `M` has `n^2` cells this also forces the entries to be distinct.
-/

namespace OMA.S_oeis_a269904

/-- `M` is a magic square with magic sum `s`: rows, columns and both main diagonals sum to `s`. -/
def IsMagic (n : ℕ) (M : Fin n → Fin n → ℕ) (s : ℕ) : Prop :=
  (∀ i, ∑ j, M i j = s) ∧ (∀ j, ∑ i, M i j = s) ∧ (∑ i, M i i = s) ∧ (∑ i, M i (Fin.rev i) = s)

/-- The entries of `M` are exactly the `n^2` primes `p, p + d, ..., p + (n^2 - 1) d` with `0 < d`. -/
def PrimeAP (n : ℕ) (M : Fin n → Fin n → ℕ) : Prop :=
  ∃ p d : ℕ, 0 < d ∧ (∀ k < n ^ 2, (p + k * d).Prime) ∧
    Set.range (fun c : Fin n × Fin n => M c.1 c.2) = {x | ∃ k < n ^ 2, x = p + k * d}

/-- The set of magic sums of `n × n` magic squares filled with primes in arithmetic progression. -/
def sums (n : ℕ) : Set ℕ :=
  {s | ∃ M : Fin n → Fin n → ℕ, PrimeAP n M ∧ IsMagic n M s}

open Classical in
/-- A269904(n): the least element of `sums n`, or `0` if `sums n` is empty. -/
noncomputable def a (n : ℕ) : ℕ :=
  if (sums n).Nonempty then sInf (sums n) else 0

theorem main : ∀ n : ℕ, 3 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a269904
