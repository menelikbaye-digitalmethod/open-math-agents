import Mathlib

/-!
# A103573: a(n) is the least integer such that floor(a(n)^(1/2)-a(n)^(1/3)) = n

Source: https://oeis.org/A103573
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The sequence (offset 0) starts 0, 10, 24, 42, 64, 90, 120, 153, 189, 229, ...
(e.g. `10^(1/2) - 10^(1/3) = 1.00784...`).

Conjecture (Robert Israel, Jul 06 2026): `a(n)` is either
`ceiling(n^2 + 2*n^(5/3) + 7/3*n^(4/3) + 2*n + 110/81*n^(2/3) + 182/243*n^(1/3))`
or `1 +` that ceiling.

Formalization notes:
* `a n` is the infimum (least element) of the set of natural numbers `m` with
  `⌊m^(1/2) - m^(1/3)⌋ = n`; roots and fractional powers are real powers.
* The statement is for every `n ≥ 0`, the offset of the OEIS entry (for `n = 0` both sides
  give `0`).
-/

namespace OMA.S_oeis_a103573

/-- A103573(n): the least `m` with `⌊m^(1/2) - m^(1/3)⌋ = n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | ⌊(m : ℝ) ^ ((1 : ℝ) / 2) - (m : ℝ) ^ ((1 : ℝ) / 3)⌋ = (n : ℤ)}

/-- The expression inside the ceiling in the conjectured formula. -/
noncomputable def f (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 + 2 * (n : ℝ) ^ ((5 : ℝ) / 3) + 7 / 3 * (n : ℝ) ^ ((4 : ℝ) / 3) + 2 * (n : ℝ) +
    110 / 81 * (n : ℝ) ^ ((2 : ℝ) / 3) + 182 / 243 * (n : ℝ) ^ ((1 : ℝ) / 3)

/-- Israel's conjecture: `a(n)` is `⌈f(n)⌉` or `1 + ⌈f(n)⌉`. -/
theorem main : ∀ n : ℕ, a n = ⌈f n⌉₊ ∨ a n = 1 + ⌈f n⌉₊ := by
  sorry

end OMA.S_oeis_a103573
