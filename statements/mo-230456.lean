import Mathlib

/-!
# Stochastic Covering Number of a Convex Set

Source: https://mathoverflow.net/questions/230456 (Steve, CC BY-SA 3.0).
Credit: @enzomorvan

Setting, as in the source: S = [0,1]^d, the points X_1, X_2, ... are independent and uniformly
distributed on S, B(x, r) is the closed Euclidean ball, r lies in (0,1), and
N = inf {n : S is contained in B(X_1, r) ∪ ... ∪ B(X_n, r)}.

What is stated. The source asks three things: the distribution of N, and if this is too hard,
whether one can at least derive some bound on the tail probability of N, and how N depends on d
and r. Only the second is a proposition, and the source gives no conjectured formula for the
first or the third. This file states the second in the form proposed in the answer on the source
page: an exponential tail bound P(N > t) ≤ C exp(-γ t) with positive constants C and γ, which may
depend on d and r but on nothing else.

Conventions.
* The source indexes the points from 1; here they are X 0, X 1, ..., so the first n balls are
  those with index in `Finset.range n`.
* N takes values in ℕ∞, with value ⊤ when no finite n works (the infimum of the empty set), so
  that the event N > t is exactly the event that the first t balls do not cover S.
* Uniformly distributed on S means: with law the Lebesgue measure conditioned on S.
* The dimension d is at least 1.
-/

namespace OMA.S_mo_230456

open MeasureTheory ProbabilityTheory

/-- The unit cube [0,1]^d in Euclidean space. -/
def cube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- The covering number: the least n such that the closed balls of radius r centred at the
first n points cover the cube, and ⊤ if there is no such n. -/
noncomputable def coveringNumber {Ω : Type*} (d : ℕ) (r : ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : cube d ⊆ ⋃ i ∈ Finset.range n, Metric.closedBall (X i ω) r), (n : ℕ∞)

theorem main : ∀ (d : ℕ) (r : ℝ), 1 ≤ d → 0 < r → r < 1 →
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
        iIndepFun X P → (∀ j, HasLaw (X j) (cond volume (cube d)) P) →
        ∀ t : ℕ, P.real {ω | (t : ℕ∞) < coveringNumber d r X ω} ≤ C * Real.exp (-γ * t) := by
  sorry

end OMA.S_mo_230456
