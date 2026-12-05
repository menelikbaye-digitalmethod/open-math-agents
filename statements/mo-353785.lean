import Mathlib

/-!
# MathOverflow 353785: Reconstructing a sine wave using square waves and Möbius inversion: L² convergence?

Source: https://mathoverflow.net/questions/353785
Credit: @YevhenDiachenko0

Let `s` be the 1-periodic square wave: `s x = 1` if `0 < fract x < 1/2`, `s x = -1` if
`1/2 < fract x < 1`, and `s x = 0` when `fract x ∈ {0, 1/2}` (as in the post; these values form a
null set and do not matter). The main question asks whether the series
`Σ_{m ≥ 0} μ(2m+1) s((2m+1)x)/(2m+1)` converges in norm in `L²(ℝ/ℤ)` to `(4/π) sin(2πx)`.
We state norm convergence literally: the squared `L²(ℝ/ℤ)` distance
`∫_0^1 (P_M x - (4/π) sin(2πx))^2 dx` tends to `0` as `M → ∞`, where `P_M` is the partial sum
over `m < M` (the functions are 1-periodic, so `[0,1]` is one period).
-/

namespace OMA.S_mo_353785

open Real Filter Topology

/-- The square wave `s`. -/
noncomputable def sqw (x : ℝ) : ℝ :=
  if 0 < Int.fract x ∧ Int.fract x < 1 / 2 then 1
  else if 1 / 2 < Int.fract x then -1 else 0

/-- Partial sum over `m < M` of `μ(2m+1) s((2m+1)x)/(2m+1)`. -/
noncomputable def partialSum (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M,
    (ArithmeticFunction.moebius (2 * m + 1) : ℝ) * sqw ((2 * m + 1 : ℝ) * x) / (2 * m + 1)

theorem main :
    Tendsto (fun M : ℕ => ∫ x in (0 : ℝ)..1, (partialSum M x - 4 / π * Real.sin (2 * π * x)) ^ 2)
      atTop (𝓝 0) := by
  sorry

end OMA.S_mo_353785
