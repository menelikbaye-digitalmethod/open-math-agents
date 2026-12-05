import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Limits of positive linear functionals: a Markov-kernel sufficient condition

Arnold Neumaier, “On limits of positive linear functionals”, MathOverflow 434652,
https://mathoverflow.net/questions/434652 (2022, CC BY-SA). The question asks
for natural sufficient conditions, and requires one map independent of the test.
Take Ω to be the uniform unit interval, Y any nonempty standard Borel space,
E and F bounded Borel real functions, μ integration, and λ the positive linear
operator induced by an arbitrary Markov kernel K. Then one can take y constant
in time and Borel in the other variable: the desired equality holds *exactly*.
This is a sufficient condition, not a characterization. The argument combines
Kallenberg's randomization lemma (Foundations of Modern Probability, Lemma
4.22 in the edition referenced by Mathlib) with kernel integration. The use of
the composite functional was noted by Jochen Glueck in the discussion.
Formalization: AndrewG179.
-/
namespace OMA.S_mo_434652

open MeasureTheory ProbabilityTheory unitInterval

/-- For all bounded measurable tests at once, the constant-in-time choice
`y(t,u) = g u` gives the target integral and hence the required limit. -/
theorem main : ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (K : Kernel I Y) [IsMarkovKernel K], ∃ g : I → Y, Measurable g ∧
      ∀ e : Y → ℝ, Measurable e → (∃ C : ℝ, ∀ y, ‖e y‖ ≤ C) →
        (∫ u : I, e (g u)) = ∫ u : I, ∫ y, e y ∂K u := by sorry

end OMA.S_mo_434652
