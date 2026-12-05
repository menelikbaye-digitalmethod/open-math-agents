import Mathlib

/-!
# A variant of Hardy's inequality for convolutions?

Source: https://mathoverflow.net/questions/460068
Credit: @pankajarm

What is stated: yes, Hardy's inequality gives the expected bound, with the same constant. For
every real K: if Hardy's inequality on R^3 holds with constant K, that is
integral of psi(x)^2 / |x|^2 dx <= K * integral of |grad psi(x)|^2 dx for all test functions psi,
then for all test functions psi and phi
integral over y of integral over x of psi(x)^2 * phi(y)^2 / |x - y|^2
  <= K * integral over y of integral over x of |grad psi(x)|^2 * phi(y)^2,
which is the inequality the asker expects (the first displayed inequality with constant K).
Reading choices: test functions are real-valued, smooth and compactly supported on
`EuclideanSpace ℝ (Fin 3)`; |grad psi(x)| is the operator norm of `fderiv ℝ ψ x`, which for a
real-valued function equals the Euclidean norm of the gradient. The double integral is written
as an iterated Bochner integral (for such test functions every integrand is integrable, since
1 / |x|^2 is locally integrable in dimension 3, so no value is an artefact of the Bochner
convention). Hardy's inequality itself is taken as the hypothesis, exactly as the asker takes
it as given (it is classical, with K = 4); the statement is the passage from it to the
two-variable bound.
Asks left out: the intermediate translated inequality is displayed in the question without the
constant K and is not stated separately; it is the key step of the proof (with K).
How it is settled: proved in the proof file, by applying the hypothesis to the translate
x -> psi(x + y) for each fixed y, translation invariance of Lebesgue measure, and monotonicity
of the outer integral.
-/

namespace OMA.S_mo_460068

open MeasureTheory

theorem main : ∀ K : ℝ,
    (∀ ψ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ →
      ∫ x, ψ x ^ 2 / ‖x‖ ^ 2 ≤ K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2) →
    ∀ ψ φ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ y, ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2
        ≤ K * ∫ y, ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 := by sorry

end OMA.S_mo_460068
