import Mathlib

namespace OMA.S_arxiv_2311_16871

private abbrev PlanePoly := MvPolynomial (Fin 2) ℤ

private def noLinearFactorAtInfinity (f : PlanePoly) (d : ℕ) : Prop :=
  let lead := MvPolynomial.homogeneousComponent d (f.map (Int.castRingHom ℚ))
  ¬ ∃ g : MvPolynomial (Fin 2) ℚ, g.totalDegree = 1 ∧ g ∣ lead

private noncomputable def countIntegralPoints (f : PlanePoly) (B : ℝ) : ℕ :=
  {x : Fin 2 → ℤ | MvPolynomial.eval x f = 0 ∧ ∀ i, |(x i : ℝ)| ≤ B}.ncard

/-- Cluckers, Dèbes, Hendel, Nguyen and Vermeulen, arXiv:2311.16871,
Conjecture 1.8 (https://arxiv.org/html/2311.16871).
The count of integral points in the height box is bounded by a constant
times `B^ε` once the highest homogeneous part has no rational linear
factor. The constant is uniform over the coefficients of the polynomial. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ f : PlanePoly,
        f.totalDegree = d → noLinearFactorAtInfinity f d →
        ∀ B : ℝ, 1 ≤ B → (countIntegralPoints f B : ℝ) ≤ C * B ^ ε := by
  sorry

end OMA.S_arxiv_2311_16871
