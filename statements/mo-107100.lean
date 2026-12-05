import Mathlib

/-!
# Weyl quantization and convexity

Source: https://mathoverflow.net/questions/107100 (Bazin, 13 September 2012)
Credit: @sobrien032

Let $C$ be a convex subset of $\mathbb R^{2n}$ and $\mathbf 1_C$ be the characteristic function of $C$. Is it true that
$$\forall u\in\mathscr S(\mathbb R^n),\quad
\langle\mathbf 1_C^{Weyl}u,u\rangle\le \Vert u\Vert_{L^2(\mathbb R^n)}^2,\tag F
$$
or more explicitly,
$
\iint_{\mathbb R^n\times\mathbb R^n}\mathbf 1_C(x,\xi)\mathscr H(u,u)(x,\xi) dx d\xi\le \Vert u\Vert_{L^2(\mathbb R^n)}^2,
$
where $\mathscr H(u,u)$ is the Wigner function given by
$$
\mathscr H(u,u)(x,\xi)=\int_{\mathbb R^n}e^{-2i\pi z\cdot \xi}
u(x+\frac{z}{2})\bar u(x-\frac{z}{2}) dz.
\tag W$$

`main` states the affirmative answer for every dimension, convex set and complex Schwartz function.

* `Config n` is the real coordinate space indexed by `Fin n`. Its product with itself
  is phase space, with the position coordinate first and the frequency coordinate second.
  The coordinate norm and Euclidean norm are equivalent and give the same Schwartz class.
  The natural-number quantifier also covers the harmless zero-dimensional case, with
  the empty dot product and the usual unit volume of the one-point space.
* The integrals use Lebesgue volume, with product volume in phase space. Restricting
  the integral to `C` implements multiplication by its indicator. Convex sets are
  Lebesgue measurable in the completed measure. The statement adds no Borel, closedness
  or boundedness hypothesis.
* `wigner` uses the coordinate dot product, the exponent `-2πi (z · ξ)`, and the two
  points `x + z/2` and `x - z/2`. The second factor is complex conjugated. The integral
  is real by the substitution `z ↦ -z`, so taking its real part gives the real Wigner function.
  The partial Fourier transform of the tensor product after the linear change of variables
  is Schwartz on phase space, making its restriction to any convex set integrable.
* The squared L² norm is the integral of the squared complex norm. The question gives
  the explicit integral in place of the Weyl-operator pairing, so a separate operator
  definition is unnecessary. The half-space observation and conjecture name are background.
-/

open MeasureTheory
open scoped SchwartzMap

namespace OMA.S_mo_107100

/-- The real coordinate space of dimension `n`. -/
abbrev Config (n : ℕ) := Fin n → ℝ

/-- The diagonal Wigner distribution with the Fourier phase in the question. -/
noncomputable def wigner {n : ℕ} (u : 𝓢(Config n, ℂ)) (x ξ : Config n) : ℝ :=
  (∫ z : Config n,
    Complex.exp ((↑(-2 * Real.pi * ∑ i : Fin n, z i * ξ i) : ℂ) * Complex.I) *
      u (x + (1 / 2 : ℝ) • z) * star (u (x - (1 / 2 : ℝ) • z))).re

/-- The proposed upper bound for every convex phase-space set. -/
theorem main : ∀ (n : ℕ) (C : Set (Config n × Config n)), Convex ℝ C →
    ∀ u : 𝓢(Config n, ℂ),
      (∫ p in C, wigner u p.1 p.2) ≤ ∫ x, ‖u x‖ ^ 2 := by
  sorry

end OMA.S_mo_107100
