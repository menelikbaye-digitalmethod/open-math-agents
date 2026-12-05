import Mathlib

/-!
# A256625: Product of the first n lucky numbers

Source: https://oeis.org/A256625

Conjectures, as stated in the %F lines of the entry:

* a(n) > A002110(n) > A000142(n) for all n>1 (conjectured).
* A000312(n) = o(a(n)) where o(a(n)) is "little o" notation (conjectured).

## Formalization notes

* Offset 1: `a 1 = 1, a 2 = 3, a 3 = 21, a 4 = 189, …`; `a n` is the product of the first `n`
  lucky numbers `1, 3, 7, 9, 13, …` (A000959), so `a n = ∏_{i < n} lucky i`.
* Lucky numbers via Ulam's sieve on the odd numbers, with the encoding of the accepted statement
  `oeis-a000959`: `s 0 i = 2i + 1`; at stage `k` the survivor `L = s k (k + 1)` is used and every
  `L`-th remaining number is removed, so the `i`-th survivor (0-indexed) is
  `s k (i + i / (L - 1))`. Positions `≤ k` no longer change after stage `k`, so
  `lucky n = s n n` (0-indexed).
* A002110(n) (offset 0) is the product of the first `n` primes: `∏_{i < n} Nat.nth Nat.Prime i`.
* A000142(n) = n!, A000312(n) = n^n.
* The two conjectures of the entry are combined as a conjunction. The little-o claim is read
  along `n → ∞` over the reals.
-/

namespace OMA.S_oeis_a256625

/-- Stages of the lucky-number sieve. -/
def s : ℕ → ℕ → ℕ
  | 0, i => 2 * i + 1
  | k + 1, i => s k (i + i / (s k (k + 1) - 1))

/-- The `n`-th lucky number (0-indexed): `1, 3, 7, 9, 13, …` -/
def lucky (n : ℕ) : ℕ := s n n

/-- A256625: the product of the first `n` lucky numbers. -/
def a (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, lucky i

/-- A002110: the product of the first `n` primes. -/
noncomputable def primorialA (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

theorem main :
    (∀ n : ℕ, 1 < n → primorialA n < a n ∧ n.factorial < primorialA n) ∧
    (fun n : ℕ => ((n : ℝ) ^ n)) =o[Filter.atTop] (fun n : ℕ => (a n : ℝ)) := by
  sorry

end OMA.S_oeis_a256625
