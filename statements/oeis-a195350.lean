import Mathlib

/-!
# OEIS A195350: the conjectured identity a(n) = A301483(n) - A303647(n-2) + A195339(n-4)

Source: https://oeis.org/A195350 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A195350 (offset 0): Expansion of (1 - 3*x - x^2)/(1 - 4*x + 2*x^3 + x^4).
Data: 1, 1, 3, 10, 37, 141, 541, 2080, 8001, ...
The conjecture, as the entry gives it:
  a(n) = A301483(n) - A303647(n-2) + A195339(n-4) (conjectured).
  (Gregory Gerard Wojnar, Apr 27 2018)

The three sequences it names, from their own entries:
* A301483 (offset 1): a(n) = floor(a(n-1)/(2^(1/3)-1)) with a(1)=1. Data: 1, 3, 11, 42, 161, ...
* A303647 (offset 1): a(n) = ceiling(a(n-1)/(2^(1/3)-1)+1), a(1)=1. Data: 1, 5, 21, 82, 317, ...
* A195339 (offset 0): Expansion of 1/(1-4*x+2*x^3+x^4). Data: 1, 4, 16, 62, 239, ...

Formalization notes:
* `a n` and `a195339 n` are the coefficients of x^n of the two rational functions, taken in
  ℚ[[x]]; the denominator has constant term 1, so its inverse there is the expansion.
* `a301483` and `a303647` follow their entries' recursions over ℝ, with 2^(1/3) the real cube
  root of 2. Both entries have offset 1; the value 0 at index 0 is padding and `main` never
  uses it.
* The entry gives no range. `main` states the identity for every n ≥ 4, which is exactly the
  set of n for which all four indices n, n, n-2, n-4 are inside the offsets of their sequences.
* The identity is stated exactly as the entry prints it. The data of the four entries contradict
  it at every n ≥ 4 they cover (n = 4: 42 - 5 + 1 = 38, while a(4) = 37; n = 5: 161 - 21 + 4 = 144,
  while a(5) = 141), so the statement is false and its negation is what gets proved.
* The sister entry A303647 carries the same relation as "a(n) = A301483(n+2) - A195350(n+2) +
  A195339(n-3) for n > 2 (conjectured). [Corrected by Qiyuan Gu, Sep 18 2026]", which in the
  indexing used here has A195339(n-5) in place of A195339(n-4); with that shift the data agree
  (n = 5: 161 - 21 + 1 = 141). The line in A195350 was not changed, and `main` is that line,
  not the corrected one.
* Controls (in the proof file): a(0..4) = 1, 1, 3, 10, 37; A301483(1..4) = 1, 3, 11, 42;
  A303647(1..2) = 1, 5; A195339(0) = 1, as in the entries.
-/

namespace OMA.S_oeis_a195350

open PowerSeries

/-- A195350: the coefficient of x^n in (1 - 3*x - x^2)/(1 - 4*x + 2*x^3 + x^4). -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((1 - 3 * X - X ^ 2) * (1 - 4 * X + 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧)⁻¹)

/-- A195339: the coefficient of x^n in 1/(1 - 4*x + 2*x^3 + x^4). -/
noncomputable def a195339 (n : ℕ) : ℚ :=
  coeff n ((1 - 4 * X + 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧)⁻¹)

/-- A301483 (offset 1): a(1) = 1, a(n) = floor(a(n-1)/(2^(1/3)-1)). -/
noncomputable def a301483 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => ⌊(a301483 (n + 1) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1)⌋

/-- A303647 (offset 1): a(1) = 1, a(n) = ceiling(a(n-1)/(2^(1/3)-1) + 1). -/
noncomputable def a303647 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => ⌈(a303647 (n + 1) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) + 1⌉

/-- The conjecture of the entry, for every n at which all its terms are defined. -/
theorem main :
    ∀ n : ℕ, 4 ≤ n → a n = (a301483 n : ℚ) - (a303647 (n - 2) : ℚ) + a195339 (n - 4) := by
  sorry

end OMA.S_oeis_a195350
