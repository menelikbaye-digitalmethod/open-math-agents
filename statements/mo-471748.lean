import Mathlib

/-!
# Size and usual height of an algebraic number (MathOverflow 471748)

Source: https://mathoverflow.net/questions/471748

Let `a` be an algebraic number of degree `n` and let `P = ∑ αₖ Xᵏ` be its minimal polynomial
over `ℤ` (coprime integer coefficients, `αₙ > 0`). The usual height is
`H(a) = max_k |αₖ|`, the house of `a` is the largest modulus of a conjugate of `a`, the
denominator of `a` is the least positive integer `u` such that `u a` is an algebraic integer
(the positive generator of the ideal of such `u`), and the size is
`s(a) = max (house a) (den a)`. The question cites Waldschmidt (Diophantine approximation on
linear algebraic groups, Lemma 3.1) for the comparison between `H(a)` and `s(a)` with the
factor `√(n+1)`, and asks for an elementary proof.

Translation choices.
* The inequality is printed in the question as `H(a) ≥ √(n+1) s(a)`. Read literally this fails
  for every rational number, for example `a = 1`, where `n = 1` and `H = s = 1`; the factor is
  on the wrong side. What Waldschmidt proves (via `house a ≤ M(a)`, `den a ≤ αₙ ≤ M(a)` and
  `M(a) ≤ √(n+1) H(a)`, where `M` is the Mahler measure) is `s(a) ≤ √(n+1) H(a)`, that is
  `H(a) ≥ s(a) / √(n+1)`. We state this intended inequality.
* `a` is a complex number algebraic over `ℚ`. The minimal polynomial over `ℤ` is encoded as an
  integer polynomial `P` that is primitive, has positive leading coefficient, and whose image
  in `ℚ[X]` is its leading coefficient times `minpoly ℚ a`. These conditions determine `P`.
* The degree `n` is `(minpoly ℚ a).natDegree`; the conjugates of `a` are the complex roots of
  `minpoly ℚ a`.
-/

namespace OMA.S_mo_471748

open Polynomial

/-- The usual height of an integer polynomial: the largest absolute value of a coefficient. -/
noncomputable def height (P : ℤ[X]) : ℕ :=
  (Finset.range (P.natDegree + 1)).sup fun k => (P.coeff k).natAbs

/-- The house of `a`: the largest modulus of a complex conjugate of `a` over `ℚ`. -/
noncomputable def house (a : ℂ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' ((minpoly ℚ a).rootSet ℂ))

/-- The denominator of `a`: the least positive integer `u` such that `u a` is an algebraic
integer. -/
noncomputable def den (a : ℂ) : ℕ :=
  sInf {u : ℕ | 0 < u ∧ IsIntegral ℤ ((u : ℂ) * a)}

/-- The size of `a`: the larger of its house and its denominator. -/
noncomputable def size (a : ℂ) : ℝ :=
  max (house a) (den a : ℝ)

/-- For an algebraic number `a` of degree `n` with minimal polynomial `P` over `ℤ`,
`s(a) ≤ √(n+1) H(a)`. -/
theorem main : ∀ (a : ℂ), IsAlgebraic ℚ a → ∀ (P : ℤ[X]), P.IsPrimitive →
    0 < P.leadingCoeff →
    P.map (Int.castRingHom ℚ) = C (P.leadingCoeff : ℚ) * minpoly ℚ a →
    size a ≤ Real.sqrt ((minpoly ℚ a).natDegree + 1) * (height P : ℝ) := by
  sorry

end OMA.S_mo_471748
