import Mathlib

/-!
# A262957: Numerators of the n-th iteration of the alternating continued fraction formed from the positive integers, starting with (1 - ...).

Source: https://oeis.org/A262957
Credit: @ceejcake

Conjecture (Robert Israel, Dec 22 2015, OEIS A262957), quoted from the entry:
a(n) is the numerator of b(n)/c(n) where
b(1) = 2, b(2) = 3, c(1) = 3, c(2) = 5,
b(n+1) = (((-1)^n*(n-1)+n*(n+2))*b(n) - (1+(-1)^n*(n+1))*b(n-1))/(n-(-1)^n),
c(n+1) = (((-1)^n*(n-1)+n*(n+2))*c(n) - (1+(-1)^n*(n+1))*c(n-1))/(n-(-1)^n).
Conjecture: b(n) and c(n) are coprime for all n, so that a(n) = b(n).

Formalization notes:
* Offset `1`. The `n`-th iteration is the finite continued fraction with terms
  `1, 2, ..., n + 1`, signs alternating `-, +, -, ...` starting after `1`, and innermost tail `1`
  whose sign continues the alternation, as in the entry's examples:
  `1 - 1/(2 + 1) = 2/3`, `1 - 1/(2 + 1/(3 - 1)) = 3/5`, `1 - 1/(2 + 1/(3 - 1/(4 + 1))) = 19/33`.
  In `x n` the term `k + 1` is followed by the sign `(-1) ^ (k + 1)` over the rest.
* `a n` is the numerator of `x n` in lowest terms (`Rat.num`).
* `b` and `c` are Israel's sequences, computed in `ℚ` with exact division, both by the
  same recurrence `israel` (`b (m + 1) = israel m (b m) (b (m - 1))` for `m ≥ 2`).
  The values at `0` are never used by the recurrence and are set to `0`.
* The statement claims, for every `n ≥ 1`: `b n` and `c n` are integers `B` and `C`,
  `x n = B / C` (Israel's description of `a(n)` as the numerator of `b(n)/c(n)`),
  `B` and `C` are coprime, and `a n = B`.
* First values of `x n`: `2/3, 3/5, 19/33, 64/111, 538/933`.
-/

namespace OMA.S_oeis_a262957

/-- The `n`-th iteration `1 - 1/(2 + 1/(3 - ... (n + 1) ± 1/1))` as a rational number. -/
def x (n : ℕ) : ℚ :=
  (List.range (n + 1)).foldr (fun (k : ℕ) (t : ℚ) => ((k : ℚ) + 1) + (-1) ^ (k + 1) / t) 1

/-- `a n` is the numerator of the `n`-th iteration in lowest terms. -/
def a (n : ℕ) : ℤ := (x n).num

/-- Israel's recurrence: the value at `m + 1` from the values `u` at `m` and `v` at `m - 1`. -/
def israel (m : ℕ) (u v : ℚ) : ℚ :=
  (((-1) ^ m * ((m : ℚ) - 1) + (m : ℚ) * ((m : ℚ) + 2)) * u
    - (1 + (-1) ^ m * ((m : ℚ) + 1)) * v) / ((m : ℚ) - (-1) ^ m)

/-- Israel's sequence `b`. -/
def b : ℕ → ℚ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | n + 3 => israel (n + 2) (b (n + 2)) (b (n + 1))

/-- Israel's sequence `c`. -/
def c : ℕ → ℚ
  | 0 => 0
  | 1 => 3
  | 2 => 5
  | n + 3 => israel (n + 2) (c (n + 2)) (c (n + 1))

/-- OEIS A262957 conjecture (Robert Israel): for `n ≥ 1`, `b n` and `c n` are coprime
integers with `x n = b n / c n`, so that `a n = b n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ B C : ℤ, b n = B ∧ c n = C ∧ x n = (B : ℚ) / C ∧ Int.gcd B C = 1 ∧ a n = B := by
  sorry

end OMA.S_oeis_a262957
