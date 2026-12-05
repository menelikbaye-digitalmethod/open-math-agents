import Mathlib

/-!
# Bitwise agreement of the binary expansions of `√2` and `√3`

Source: https://mathoverflow.net/questions/209664
Credit: @jarrettbranch

Let `√2 = 1.a_1 a_2 …` and `√3 = 1.b_1 b_2 …` in binary, and `n = 0.c_1 c_2 …` (binary) with
`c_i = 1` if `a_i = b_i` and `0` otherwise. *There is no reason to believe that it is rational, but
it isn't clear how to prove that it is irrational or transcendental.*

Conventions:
* The `i`-th binary digit after the point of `x ≥ 0` is `⌊2^i x⌋ mod 2`.
* `main` states that `n = Σ_{i ≥ 1} c_i / 2^i` is irrational.
-/

namespace OMA.S_mo_209664

/-- The `i`-th binary digit after the point. -/
noncomputable def digit (x : ℝ) (i : ℕ) : ℕ := ⌊2 ^ i * x⌋₊ % 2

/-- The number `n`. -/
noncomputable def c : ℝ :=
  ∑' i : ℕ, (if digit (Real.sqrt 2) (i + 1) = digit (Real.sqrt 3) (i + 1) then 1 else 0) /
    (2 : ℝ) ^ (i + 1)

/-- The irrationality of `n`, as expected in mo-209664. -/
theorem main : Irrational c := by
  sorry

end OMA.S_mo_209664
