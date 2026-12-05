import Mathlib

/-!
# Oscillatory asymptotics of the level-seven sequence A279613

Source: https://oeis.org/A279613
Credit: @romechenko

Use the zero-based sequence from Theorem 6.5 of O'Brien's thesis
(https://hdl.handle.net/10179/11137). Section 8.5.3, equation (8.20)
and the least-squares fit, gives the frequency from the characteristic
roots and a constant phase shift. We place the phase outside the
factor of n, as in the fit. The displayed decimal amplitude and phase
are estimates. The limit uses an additive error after normalization,
so it also applies along subsequences where the cosine is small.
-/

open Filter
open scoped Topology

namespace OMA.S_oeis_a279613

def u7 : ℕ → ℚ
  | 0 => 1
  | 1 => -7
  | 2 => 42
  | 3 => -231
  | n + 4 =>
    let x : ℚ := (n : ℚ) + 3
    let P := 26 * x^4 + 52 * x^3 + 58 * x^2 + 32 * x + 7
    let Q := 267 * x^4 + 268 * x^2 + 18
    let R := 1274 * x^4 - 2548 * x^3 + 2842 * x^2 - 1568 * x + 343
    let S := 2401 * (x - 1)^4
    let numerator := P * u7 (n + 3) + Q * u7 (n + 2) + R * u7 (n + 1) + S * u7 n
    (-numerator) / (x + 1)^4

theorem main :
    ∃ A β : ℝ, 0 < A ∧
      Tendsto
        (fun n : ℕ =>
          (n : ℝ) ^ (4 / 3 : ℝ) * (u7 n : ℝ) / (7 : ℝ)^n -
            A * Real.cos ((n : ℝ) * (Real.arctan (3 * Real.sqrt 3 / 13) - Real.pi) + β))
        atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a279613
