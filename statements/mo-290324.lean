import Mathlib

/-!
# A convergent series for the nested trigonometric integral

Source: https://mathoverflow.net/questions/290324
Credit: @marcusbuffett

For every real parameter `a` and `-1 < b < 0`, the integral of
`sin (a * cos φ) / (1 + b * cos φ)` over a full period equals the
series obtained by multiplying the sine series by the geometric series
and integrating the even cosine moments.
-/

namespace OMA.S_mo_290324

open scoped BigOperators

noncomputable def cosineMoment (d : ℕ) : ℝ :=
  if d % 2 = 0 then
    2 * Real.pi * ∏ i ∈ Finset.range (d / 2), (2 * (i : ℝ) + 1) / (2 * i + 2)
  else 0

theorem main :
    ∀ a b : ℝ, -1 < b → b < 0 →
      HasSum (fun ij : ℕ × ℕ =>
        ((-1) ^ ij.1 * a ^ (2 * ij.1 + 1) / (Nat.factorial (2 * ij.1 + 1) : ℝ)) *
          (-b) ^ ij.2 * cosineMoment (2 * ij.1 + 1 + ij.2))
        (∫ φ in (0 : ℝ)..2 * Real.pi, Real.sin (a * Real.cos φ) / (1 + b * Real.cos φ)) := by
  sorry

end OMA.S_mo_290324
