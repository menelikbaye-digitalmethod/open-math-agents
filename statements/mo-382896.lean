import Mathlib

/-!
# On the stabilizer in `GL(2, ℤ)` of a real quadratic irrationality

Source: https://mathoverflow.net/questions/382896
Credit: @yhay81

Let `θ` be a real quadratic irrationality of type `(a, b, c)`: `a ≠ 0`, `Δ = b² - 4ac` is not a
square and `θ = (b + √Δ) / (2a)` (the type is unique, so `gcd(a, b, c) = 1`). The question quotes
the result (Halter-Koch, Quadratic Irrationals, Theorem 5.2.10) that the map
`[[k, l], [m, n]] ↦ mθ + n` from the stabilizer of `θ` in `GL(2, ℤ)` (acting by fractional
linear transformations) to the unit group `𝒪_Δ^×` of the quadratic order of discriminant `Δ` is
an isomorphism, with inverse `(u + v√Δ)/2 ↦ [[(u + bv)/2, -cv], [av, (u - bv)/2]]`, and asks for
a traditional attribution of this result.

Stated here: the quoted result, for `Δ > 0` (a real quadratic irrationality).
* An integer matrix `g` is in `GL(2, ℤ)` when its determinant is a unit. It fixes `θ` when
  `(kθ + l)/(mθ + n) = θ`, written without the denominator as `kθ + l = θ (mθ + n)` (the
  denominator `mθ + n` is never `0` since `θ` is irrational).
* The units of `𝒪_Δ` are the numbers `(u + v√Δ)/2` with `u, v ∈ ℤ` and `u² - Δv² = ±4`.
* The map sends the stabilizer into the units, is multiplicative (and the stabilizer is closed
  under products), is injective, and every unit `(u + v√Δ)/2` is the image of the stated
  matrix `[[(u + bv)/2, -cv], [av, (u - bv)/2]]`, which has integer entries and fixes `θ`.

Not stated here: the attribution, which is the actual question.
-/

namespace OMA.S_mo_382896

/-- The stabilizer of `θ = (b + √Δ)/(2a)` in `GL(2, ℤ)` is isomorphic to the unit group of the
quadratic order of discriminant `Δ` via `[[k, l], [m, n]] ↦ mθ + n`. -/
theorem main :
    ∀ a b c : ℤ, a ≠ 0 → Int.gcd a (Int.gcd b c) = 1 → 0 < b ^ 2 - 4 * a * c →
      ¬ IsSquare (b ^ 2 - 4 * a * c) →
      let D : ℤ := b ^ 2 - 4 * a * c
      let θ : ℝ := ((b : ℝ) + Real.sqrt (D : ℝ)) / (2 * (a : ℝ))
      let S : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
        {g | IsUnit g.det ∧ (g 0 0 : ℝ) * θ + (g 0 1 : ℝ) = θ * ((g 1 0 : ℝ) * θ + (g 1 1 : ℝ))}
      let U : Set ℝ :=
        {x | ∃ u v : ℤ, (u ^ 2 - D * v ^ 2 = 4 ∨ u ^ 2 - D * v ^ 2 = -4) ∧
          x = ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)) / 2}
      let φ : Matrix (Fin 2) (Fin 2) ℤ → ℝ := fun g => (g 1 0 : ℝ) * θ + (g 1 1 : ℝ)
      (∀ g ∈ S, φ g ∈ U) ∧
        (∀ g ∈ S, ∀ h ∈ S, g * h ∈ S ∧ φ (g * h) = φ g * φ h) ∧
        Set.InjOn φ S ∧
        ∀ u v : ℤ, (u ^ 2 - D * v ^ 2 = 4 ∨ u ^ 2 - D * v ^ 2 = -4) →
          ∃ g ∈ S, φ g = ((u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)) / 2 ∧
            2 * g 0 0 = u + b * v ∧ g 0 1 = -(c * v) ∧ g 1 0 = a * v ∧
            2 * g 1 1 = u - b * v := by
  sorry

end OMA.S_mo_382896
