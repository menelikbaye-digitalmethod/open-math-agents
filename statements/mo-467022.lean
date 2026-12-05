import Mathlib

/-!
# Anti-concentration of polynomials under the uniform measure on the sphere

Source: https://mathoverflow.net/questions/467022
Credit: Sudharsan Rajendiran

Let `X` be uniformly distributed on the unit sphere of `ℝⁿ` and let `P` be a polynomial of
degree `d` with `Var[P(X)] = 1`. The asker (MathOverflow, 2024) asks whether there are constants
`c(n,d) > 0` and `c'(n,d)` such that `Pr[|P(X)| ≤ ε] ≤ c'(n,d) ε^{c(n,d)}` for every `ε ≥ 0`,
and asks for tools to prove such a bound; we state the expected positive answer.

Conventions:
* The uniform probability measure on the unit sphere of `EuclideanSpace ℝ (Fin n)` is the
  normalisation of Mathlib's `Measure.toSphere` of Lebesgue measure.
* Polynomials are `MvPolynomial (Fin n) ℝ` of total degree exactly `d`, evaluated at the
  coordinates of the point.
* We assume `n ≥ 2` (added hypothesis): for `n = 1` the sphere is `{-1, 1}` and the polynomial
  `1 - x` has variance `1` but vanishes with probability `1/2`, so the bound fails at `ε = 0`.
* `ε ^ c` is the real power; the constants may depend on `n` and `d` only.
-/

namespace OMA.S_mo_467022

open MeasureTheory ProbabilityTheory Metric

/-- The uniform probability measure on the unit sphere of `ℝⁿ`. -/
noncomputable def unifSphere (n : ℕ) : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Evaluation of a polynomial at a point of the sphere. -/
noncomputable def evalS {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  MvPolynomial.eval (fun i => (x : EuclideanSpace ℝ (Fin n)) i) P

theorem main :
    ∀ n d : ℕ, 2 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ c' : ℝ,
      ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree = d →
        variance (evalS P) (unifSphere n) = 1 →
        ∀ ε : ℝ, 0 ≤ ε →
          ((unifSphere n) {x | |evalS P x| ≤ ε}).toReal ≤ c' * ε ^ c := by
  sorry

end OMA.S_mo_467022
