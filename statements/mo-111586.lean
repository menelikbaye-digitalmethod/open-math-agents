import Mathlib

/-!
# Error Function limes

Source: https://mathoverflow.net/questions/111586
Credit: @jaredwilder

The asker: how to calculate `∏_{n=1}^∞ erf(n)`, with `erf(z) = (2/√π) ∫_0^z e^{-t²} dt`;
they state it is something like `0,84`. The precise proposition: the infinite product
converges and its value lies strictly between `0.83` and `0.85`.

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- `erf` is defined exactly by the asker's formula, as an interval integral from `0` to `x`.
- The product runs over `n = 1, 2, 3, ...`, indexed in Lean as `n + 1` for `n : ℕ`.
- Convergence is Mathlib's `Multipliable` (unconditional convergence of the product in `ℝ`), value `tprod`.
- `something like 0,84` is read as the open window `0.83 < ∏ < 0.85`.
-/

namespace OMA.S_mo_111586

/-- The error function, `erf x = (2/√π) ∫_0^x e^{-t²} dt`. -/
noncomputable def erf (x : ℝ) : ℝ := 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

/-- `∏_{n ≥ 1} erf(n)` converges and is about `0.84`. -/
theorem main :
    Multipliable (fun n : ℕ => erf (n + 1)) ∧
      83 / 100 < ∏' n : ℕ, erf (n + 1) ∧ ∏' n : ℕ, erf (n + 1) < 85 / 100 := by
  sorry

end OMA.S_mo_111586
