import Mathlib

/-!
# Weak Morrey Spaces

Source: https://mathoverflow.net/questions/205874
Credit: @pankajarm

What is stated: the asker shows that bounded functions lie in the weak Morrey space
W M^{p,n}(R^n) (the endpoint lambda = n) and asks whether the converse embedding of
W M^{p,n}(R^n) into L^infinity(R^n) is true. It is: if f is a measurable real function on R^n
whose weak Morrey quantity
  r^(-n/p) * t * |{y in B(x,r) : |f(y)| > t}|^(1/p)
is bounded by one constant C over all centres x, all radii r > 0 and all levels t > 0 (that is,
the weak Morrey norm with lambda = n is finite), then f is essentially bounded: there is M with
|f(y)| <= M for almost every y.
Reading choices: R^n is EuclideanSpace R (Fin n) with Lebesgue measure `volume`; B(x,r) is the open
ball `Metric.ball x r`; 1 <= p < infinity is a real exponent; the supremum over x, r, t being finite
is written as a uniform bound by a real constant C; the measure of the level set inside a ball is
finite, so `ENNReal.toReal` loses nothing; real powers are `Real.rpow`. Membership in L^infinity is
written as an almost-everywhere bound by a real constant. Every n is allowed (n = 0 is harmless).
Asks left out: an explicit bound of the L^infinity norm by the weak Morrey norm, and the question
for which other values of lambda the weak Morrey space is trivial.
How it is settled: proved in the proof file, from the Lebesgue density theorem: for a large level t
the set {|f| > t} has density at most q < 1 at every point, so it is a null set.
-/

namespace OMA.S_mo_205874

theorem main : ∀ (n : ℕ) (p : ℝ), 1 ≤ p → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Measurable f →
    (∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin n)) (r t : ℝ), 0 < r → 0 < t →
      r ^ (-((n : ℝ) / p)) *
        (t * (MeasureTheory.volume (Metric.ball x r ∩ {y | t < |f y|})).toReal ^ (1 / p)) ≤ C) →
    ∃ M : ℝ, ∀ᵐ y ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))),
      |f y| ≤ M := by sorry

end OMA.S_mo_205874
