import Mathlib

/-!
# Bounding distance to an intersection of semialgebraic sets

Source: https://mathoverflow.net/questions/478498

The question: given any two semialgebraic sets P and Q in ℝⁿ, are there positive
constants C and θ such that for every point x of ℝⁿ
  dist(x, P ∩ Q) ^ θ ≤ C * max (dist(x, P), dist(x, Q)) ?

Formalisation notes.
* ℝⁿ is `EuclideanSpace ℝ (Fin n)` with the Euclidean distance, and dist(x, S) is
  `Metric.infDist x S`, the infimum of the distances from x to the points of S.
* Mathlib has no semialgebraic sets, so `IsSemialgebraic` below gives the standard
  definition: a finite union of sets of the form
  {x | f₁ x = 0, …, f_r x = 0, g₁ x > 0, …, g_s x > 0}
  with real polynomials fᵢ, gⱼ in the n coordinates (`MvPolynomial (Fin n) ℝ`,
  evaluated at the coordinate vector `x.ofLp`). Every finite Boolean combination of
  polynomial equations and strict polynomial inequalities is of this form.
* The question tacitly assumes that P ∩ Q is nonempty (the distance to the empty set
  is not a real number), so this is added as a hypothesis. Lean's `Metric.infDist` to
  the empty set is 0, which would otherwise make the empty case trivially true.
* The sets P and Q are arbitrary semialgebraic sets, not required to be closed or
  convex, as in the question.
-/

namespace OMA.S_mo_478498

/-- A subset of ℝⁿ is semialgebraic if it is a finite union of sets each cut out by
finitely many polynomial equations `f = 0` and strict polynomial inequalities `g > 0`. -/
def IsSemialgebraic {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (k : ℕ) (eqs pos : Fin k → List (MvPolynomial (Fin n) ℝ)),
    S = ⋃ i : Fin k, {x : EuclideanSpace ℝ (Fin n) |
      (∀ f ∈ eqs i, MvPolynomial.eval x.ofLp f = 0) ∧
        ∀ g ∈ pos i, 0 < MvPolynomial.eval x.ofLp g}

theorem main : ∀ (n : ℕ) (P Q : Set (EuclideanSpace ℝ (Fin n))),
    IsSemialgebraic P → IsSemialgebraic Q → (P ∩ Q).Nonempty →
      ∃ C : ℝ, 0 < C ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        Metric.infDist x (P ∩ Q) ^ θ ≤ C * max (Metric.infDist x P) (Metric.infDist x Q) := by
  sorry

end OMA.S_mo_478498
