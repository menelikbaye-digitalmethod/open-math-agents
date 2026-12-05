import Mathlib

/-!
# Euler's value of ζ(2)

The question recalls Passare's computation of `ζ(2) = ∑ 1/n²` from the amoeba of `1 + z + w = 0` and asks
how to reach `ζ(2n)` the same way. Formalized here: the value that computation reaches,
`∑ 1/n² = π²/6` (the `n = 0` term is `1/0 = 0` under Lean's convention, so the sum runs over `n ≥ 1`).

Source: https://mathoverflow.net/questions/248139
-/

namespace OMA.S_mo_248139

theorem main : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  sorry

end OMA.S_mo_248139
