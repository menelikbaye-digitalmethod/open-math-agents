import Mathlib

/-!
# Are all trigonometric polynomials from the 3-torus to the 3-sphere homotopically trivial?

Source: https://mathoverflow.net/questions/377202 (Vincent Nesme, CC BY-SA 4.0).
Credit: @jeremyfo

The source: consider maps from the 3-torus `𝕋³ ≃ (ℝ/2πℤ)³` to the 3-sphere `S³ ⊂ ℝ⁴`. A
"trigonometric polynomial" is a map `f : (ℝ/2πℤ)³ → ℝ⁴`,
`(x, y, z) ↦ (f₁(x,y,z), f₂(x,y,z), f₃(x,y,z), f₄(x,y,z))`, such that each component is a
polynomial in `sin x`, `cos x`, `sin y`, `cos y`, `sin z` and `cos z`; the image has to be
included in `S³`, so `∑ᵢ fᵢ(x,y,z)² = 1` for every `(x, y, z)`. "Is it true, as I suspect, that
all trigonometric polynomials from `𝕋³` to `S³` are homotopic to a constant function?"

`main` states the positive answer.

Reading choices, where the source leaves something implicit:
* The torus is taken as the product of three unit circles in `ℂ` (`Fin 3 → Circle`); the
  point with angles `(x₁, x₂, x₃)` is `(e^{i x₁}, e^{i x₂}, e^{i x₃})`, so `cos xⱼ` and
  `sin xⱼ` are the real and imaginary parts of the `j`-th coordinate.
* The polynomials have real coefficients, in six variables: `Sum.inl j` stands for `cos xⱼ`
  and `Sum.inr j` for `sin xⱼ`.
* `S³` is the unit sphere of `EuclideanSpace ℝ (Fin 4)`; the condition `∑ᵢ fᵢ² = 1` is carried
  by the type of `f`.
* "Homotopic to a constant function" is `ContinuousMap.Nullhomotopic`, as maps into the
  sphere.

Status (not part of the statement): in a comment Johannes Ebert writes that every polynomial
map from an `n`-torus to `Sⁿ` is nullhomotopic for `n ≥ 2`, citing Loday, "Applications
algébriques du tore dans la sphère et de `S^p × S^q` dans `S^{p+q}`" (K-theoretic methods);
the author accepted this as an answer to the first question. No answer was posted.

Not stated here: the second question of the source (whether a null-homotopy can be made
entirely of trigonometric polynomials), and the variant for maps into `SU(m)`.
-/

namespace OMA.S_mo_377202

/-- The point `(cos x₁, cos x₂, cos x₃, sin x₁, sin x₂, sin x₃)` attached to the point
`(e^{i x₁}, e^{i x₂}, e^{i x₃})` of the 3-torus. -/
def trigPoint (z : Fin 3 → Circle) : Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim (fun j => (z j : ℂ).re) (fun j => (z j : ℂ).im)

theorem main :
    ∀ (P : Fin 4 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ)
      (f : C(Fin 3 → Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (∀ (z : Fin 3 → Circle) (i : Fin 4),
        (f z : EuclideanSpace ℝ (Fin 4)) i = MvPolynomial.eval (trigPoint z) (P i)) →
      f.Nullhomotopic := by
  sorry

end OMA.S_mo_377202
