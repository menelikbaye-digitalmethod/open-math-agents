import Mathlib

/-!
# Spectral perturbation bound for a normal element of a C*-algebra

Source: https://arxiv.org/abs/2104.10766, Lemma 2.3 (Rufus Willett and Guoliang Yu,
'The UCT for C*-algebras with finite complexity')

Let a and b be elements of a unital C*-algebra, with b normal. Then every point z of the
spectrum of a lies within distance ‖a - b‖ of the spectrum of b.

Modelling notes: the unital C*-algebra is a Mathlib `CStarAlgebra` (which is unital), the
spectrum is the complex spectrum `spectrum ℂ`, normality of b is `IsStarNormal b`, and a is
arbitrary. The distance from z to the spectrum of b is `Metric.infDist`. This is an auxiliary
lemma of the paper; the paper's main result (the UCT for C*-algebras of finite complexity) is
not what is stated here.
-/

namespace OMA.S_arxiv_2104_10766

/-- Lemma 2.3 of Willett and Yu: for a, b in a unital C*-algebra with b normal, every z in the
spectrum of a satisfies dist(z, spectrum b) ≤ ‖a - b‖. -/
theorem main : ∀ {A : Type*} [CStarAlgebra A] (a b : A) [IsStarNormal b],
    ∀ z ∈ spectrum ℂ a, Metric.infDist z (spectrum ℂ b) ≤ ‖a - b‖ := by
  sorry

end OMA.S_arxiv_2104_10766
