import Mathlib

/-!
# The type (B) question for well-bounded operators

Stoneham, §2.1, gives the polynomial AC-norm criterion for well-boundedness and
the weak compactness criterion for type (B). The polynomials are dense in AC
on any nondegenerate compact interval, so testing the closed unit ball of
polynomials has the same weak closure of its orbit as testing the full AC ball.

Source: https://arxiv.org/abs/2208.08633
-/

namespace OMA.S_arxiv_2208_08633

open Polynomial
open scoped Interval

/-- The absolutely continuous function norm of a polynomial on a real interval. -/
noncomputable def acNorm (a b : ℝ) (q : Polynomial ℂ) : ℝ :=
  ‖q.eval (a : ℂ)‖ + ∫ t in a..b, ‖q.derivative.eval (t : ℂ)‖

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The defining uniform bound for the polynomial functional calculus. -/
def boundedOn (a b : ℝ) (T : X →L[ℂ] X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q : Polynomial ℂ, ‖aeval T q‖ ≤ C * acNorm a b q

/-- Pointwise weak compactness of the calculus on the AC unit ball. -/
def compactOrbitsOn (a b : ℝ) (T : X →L[ℂ] X) : Prop :=
  ∀ x : X, IsCompact (closure ((fun q : Polynomial ℂ =>
    toWeakSpace ℂ X ((aeval T q) x)) '' {q | acNorm a b q ≤ 1}))

/-- Does a nonreflexive complex Banach space exist on which every well-bounded
operator has a type (B) calculus? -/
theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
      ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) ∧
      ∀ T : X →L[ℂ] X,
        (∃ a b : ℝ, a < b ∧ boundedOn a b T) →
          ∃ a b : ℝ, a < b ∧ boundedOn a b T ∧ compactOrbitsOn a b T := by
  sorry

end OMA.S_arxiv_2208_08633
