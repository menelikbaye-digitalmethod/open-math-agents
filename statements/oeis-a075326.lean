import Mathlib

/-!
# OEIS A075326: anti-Fibonacci numbers

Source: https://oeis.org/A075326
Credit: Sudharsan Rajendiran

A075326 (offset 0): start with `a(0) = 0`, and extend by the rule that the next term is the sum of
the two smallest numbers that are not in the sequence nor were used to form an earlier sum.
Augusto Santi stated the following conjectures (Aug 16 2025), all included here as a conjunction:
(1) after the first `0`, the residues mod 5 all fall in the classes 3 and 4;
(2) more generally, for the anti-`k`-nacci sequences the residues mod `k^2 + 1` all fall in `k`
consecutive classes, the first being `ceiling((k^2+1)/2)`;
(3) besides the (known) progressions `10k+3`, `20k+9`, `40k+18`, the remaining terms all belong
to the forms `40k+38` and `40k+39`, i.e. every term after `a(0)` is in one of these five classes;
(4) the sequence contains all squares of the numbers of the form `10k+3` and `10k+7`, and all
cubes of the numbers of the form `10k+7`, for `k ≥ 0`.

Conventions: the anti-`k`-nacci sequence starts with `0`; its next term is the sum of the `k`
smallest numbers that are neither terms nor previously used summands (for `k = 2` this is
A075326; `k = 3, 4` give A265389, A299405 with the initial `0`). The state after `n` steps is
`(term n, used set)`, where the used set contains all terms and all used summands, and the `i`-th
smallest unused number is `Nat.nth (· ∉ U) i` (0-indexed). Claim (2) is stated for `k ≥ 2`
(for `k = 1` the construction is degenerate) and `n ≥ 1`; `ceiling((k^2+1)/2) = (k^2+2)/2`.
-/

namespace OMA.S_oeis_a075326

/-- The anti-`k`-nacci process: `(term n, set of terms and used summands)`. -/
noncomputable def st (k : ℕ) : ℕ → ℕ × Finset ℕ
  | 0 => (0, {0})
  | n + 1 =>
    let U := (st k n).2
    let s := ∑ i ∈ Finset.range k, Nat.nth (fun m => m ∉ U) i
    (s, U ∪ (Finset.range k).image (fun i => Nat.nth (fun m => m ∉ U) i) ∪ {s})

/-- The anti-`k`-nacci sequence. -/
noncomputable def anti (k n : ℕ) : ℕ := (st k n).1

/-- A075326(n): the anti-Fibonacci numbers. -/
noncomputable def a (n : ℕ) : ℕ := anti 2 n

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n % 5 = 3 ∨ a n % 5 = 4) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, 1 ≤ n →
      ∃ i < k, anti k n % (k ^ 2 + 1) = ((k ^ 2 + 2) / 2 + i) % (k ^ 2 + 1)) ∧
    (∀ n : ℕ, 1 ≤ n → a n % 10 = 3 ∨ a n % 20 = 9 ∨ a n % 40 = 18 ∨ a n % 40 = 38 ∨
      a n % 40 = 39) ∧
    (∀ j : ℕ, (j % 10 = 3 ∨ j % 10 = 7) → ∃ n : ℕ, a n = j ^ 2) ∧
    (∀ j : ℕ, j % 10 = 7 → ∃ n : ℕ, a n = j ^ 3) := by
  sorry

end OMA.S_oeis_a075326
