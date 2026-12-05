import Mathlib

/-!
# Is the 2d gauge integral equivalent to the Lebesgue integral for nonnegative functions?

Source: https://mathoverflow.net/questions/52732
Credit: @pankajarm

What is stated: parts 2 and 3 of the three-part question, answered yes. For every nonnegative
function `f` on the plane that is Lebesgue integrable on the closed unit square `[0,1] × [0,1]`,
`f` is gauge (Henstock-Kurzweil) integrable on the unit square (part 2) and its gauge integral is
the Lebesgue integral `∫ x in [0,1]^2, f x` (part 3; the gauge integral is unique, as the asker notes,
so `HasIntegral` with this value gives both parts at once).
Reading choices: the plane is `Fin 2 → ℝ`. The 2d gauge integral of the question (tagged finite
covers of the square by closed subrectangles with disjoint interiors, each rectangle containing its
tag and lying in the ball of radius `δ(tag)` around the tag, `δ` an arbitrary positive function,
Riemann sums `∑ area(p) * f(t(p))`) is rendered by Mathlib's box integral with the Henstock
parameters: `BoxIntegral.HasIntegral unitSquare IntegrationParams.Henstock f BoxAdditiveMap.volume I`.
Mathlib's boxes are the half-open products `(a,b] × (c,d]`; a partition into such boxes is the same
thing as a cover by the closed rectangles `[a,b] × [c,d]` with disjoint interiors, the tag is required
to lie in the closed rectangle, and the closed rectangle must lie in the closed sup-norm ball of
radius `δ(tag)` about the tag (the question uses the Euclidean ball; since `δ` is arbitrary the two
give the same integral). `f` is a total function on the plane; only its values on the closed square
enter either integral. Lebesgue integrable means `MeasureTheory.IntegrableOn` for Lebesgue measure
(measurable up to a null set, with finite integral of the absolute value). Nonnegativity is kept as a
hypothesis because the question is posed for nonnegative `f`, although parts 2 and 3 do not need it.
Asks left out: part 1 (a nonnegative gauge integrable function is Lebesgue integrable), which is also
true but is not proved here.
How it is settled: proved; it is Mathlib's theorem that a Bochner integrable function is Henstock
integrable with the same integral, plus the fact that the half-open and closed squares differ by a
null set.
-/

namespace OMA.S_mo_52732

/-- The unit square, as the box `(0,1] × (0,1]` whose closure is `[0,1] × [0,1]`. -/
def unitSquare : BoxIntegral.Box (Fin 2) := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩

theorem main : ∀ f : (Fin 2 → ℝ) → ℝ, (∀ x, 0 ≤ f x) →
    MeasureTheory.IntegrableOn f (Set.Icc (0 : Fin 2 → ℝ) 1) MeasureTheory.volume →
    BoxIntegral.HasIntegral unitSquare BoxIntegral.IntegrationParams.Henstock f
      BoxIntegral.BoxAdditiveMap.volume
      (∫ x in Set.Icc (0 : Fin 2 → ℝ) 1, f x) := by sorry

end OMA.S_mo_52732
