import Mathlib

/-!
# Boersma-Glasser differentiation formula for half-integer Bessel functions, n = 1, 2, 3

The question quotes the formula of Boersma and Glasser
`(1 - (sqrt(z^2+a^2)/z) d/dz)^n [z^(n-1/2) K_(n-1/2)(z)] = (z + sqrt(z^2+a^2))^n z^(-1/2) K_(1/2)(z)`.

Formalized here: the special cases n = 1, 2, 3, for every real a and every z > 0. Mathlib has no
modified Bessel function K, so for these half-integer orders K_(m+1/2) is replaced by its standard
closed form `sqrt(pi/(2z)) e^(-z) * sum_{k=0}^m (m+k)!/(k! (m-k)!) (2z)^(-k)` (this is a known
identity, taken as the definition here and not proved). The differential operator is a `def` using
`deriv`. The general-n formula and the group-theoretic interpretation asked about are not formalized.

Source: https://mathoverflow.net/questions/183107
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_183107

/-- The operator `f ↦ f - (sqrt(z^2+a^2)/z) f'`. -/
noncomputable def T (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun z => f z - Real.sqrt (z ^ 2 + a ^ 2) / z * deriv f z

/-- Closed form of the modified Bessel function `K_(m+1/2)(z)`. -/
noncomputable def Kh (m : ℕ) (z : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) *
    ∑ k ∈ Finset.range (m + 1),
      ((m + k).factorial : ℝ) / ((k.factorial * (m - k).factorial : ℕ) : ℝ) / (2 * z) ^ k

theorem main : ∀ n ∈ ({1, 2, 3} : Finset ℕ), ∀ a z : ℝ, 0 < z →
    ((T a)^[n] (fun w => w ^ ((n : ℝ) - 1 / 2) * Kh (n - 1) w)) z =
      (z + Real.sqrt (z ^ 2 + a ^ 2)) ^ n * z ^ (-(1 / 2 : ℝ)) * Kh 0 z := by sorry

end OMA.S_mo_183107
