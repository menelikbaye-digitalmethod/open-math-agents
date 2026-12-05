import Mathlib

/-!
# A variant of disintegration theorem where the assumptions on $f$ and $g$ are exchanged

Source: https://mathoverflow.net/questions/435033
Credit: @pankajarm

What is stated: Let mu be a probability measure on X, pi : X -> Y measurable, nu the push-forward
of mu by pi, and (mu_y) a disintegration: a Markov kernel `κ` from Y to X (this encodes that each
mu_y is a probability measure and the measurability property of the theorem) such that the
identity (star)
  int_X f (g o pi) d mu = int_Y (int_X f d mu_y) g(y) d nu(y)
holds for all bounded measurable f : X -> C and all nu-integrable g : Y -> C. The asker asks
whether the variant with the assumptions exchanged (f is mu-integrable, g is bounded measurable)
is possible, the difficulty being the integrability of f with respect to the mu_y. The statement
says yes: for every mu-integrable f and every bounded measurable g,
(1) f is mu_y-integrable for nu-almost every y (this is the correct replacement of the asker's
    for all y, which cannot be expected);
(2) y -> (int_X f d mu_y) g(y) is nu-integrable;
(3) the identity (star) holds for f and g.
Reading choices: the disintegration is taken as given, as in the question (its existence is the
quoted theorem); only the properties quoted there are used, namely the measurability property and
(star) for bounded f and integrable g. X is an arbitrary measurable space (the Polish assumption
of the question is only needed for the existence of the disintegration, so the statement is more
general). Integrals are Bochner integrals, bounded means bounded in norm by a constant.
Asks left out: none (the asker's attempted approximation argument is not followed; the measurability
of y -> int f d mu_y holds in the almost-everywhere sense contained in (2)).
How it is settled: proved. Testing (star) on indicators shows that the law of x -> (pi x, x) is
the composition-product of nu and the kernel; the claims then follow from the Fubini theorem
for composition-products.
-/

namespace OMA.S_mo_435033

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
      [IsProbabilityMeasure μ] (π : X → Y) (κ : Kernel Y X) [IsMarkovKernel κ],
      Measurable π →
      (∀ (f : X → ℂ) (g : Y → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
        Integrable g (μ.map π) →
        ∫ x, f x * g (π x) ∂μ = ∫ y, (∫ x, f x ∂(κ y)) * g y ∂(μ.map π)) →
      ∀ (f : X → ℂ) (g : Y → ℂ), Integrable f μ → Measurable g → (∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) →
        (∀ᵐ y ∂(μ.map π), Integrable f (κ y)) ∧
        Integrable (fun y => (∫ x, f x ∂(κ y)) * g y) (μ.map π) ∧
        ∫ x, f x * g (π x) ∂μ = ∫ y, (∫ x, f x ∂(κ y)) * g y ∂(μ.map π) := by sorry

end OMA.S_mo_435033
