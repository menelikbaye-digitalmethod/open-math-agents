import Mathlib

/-!
# Probability lower bound for subset-sum approximation of points in a ball

Source: https://mathoverflow.net/questions/363259
Credit: @jaredwilder

READING CHOICES:
- We formalize the author's higher-dimensional generalization, with real
  Euclidean space Fin m → ℝ and the closed radius-r ball.
- Integers n≥1 and 1≤k≤n give the sample size and maximal nonempty
  subset cardinality, exactly as in the question.
- A collection of n samples is modeled as a function Fin n → Point m.
  The subset sum is a Finset.sum over the selected indices.
- The uniform law on the unit ball is ProbabilityTheory.cond of volume
  on the unit closed ball, a standard continuous uniform distribution.
- The joint sample law is any measure whose first marginal is the
  uniform unit-ball law. An iid uniform sample law satisfies this,
  and independence is not required by this particular bound.
- The main theorem provides an explicit probability lower bound:
  when eps ≥ r, the probability that one sample is in the ball
  of radius eps-r; otherwise the lower bound is zero.
- This is a rigorous elementary lower bound, not a claim of asymptotic
  sharpness. In the most interesting small-eps regime eps < r it
  is trivial; a nontrivial bound there is not asserted.
-/

namespace OMA.S_mo_363259

abbrev Point (m : ℕ) := EuclideanSpace ℝ (Fin m)

def ApproxEvent (m n k : ℕ) (r eps : ℝ) (z : Fin n → Point m) : Prop :=
  ∀ x : Point m, ‖x‖ ≤ r →
    ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ k ∧
      ‖(∑ i ∈ S, z i) - x‖ ≤ eps

theorem main :
    ∀ (m n k : ℕ) (r eps : ℝ)
      (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
      (hr : 0 ≤ r) (hr1 : r < 1) (heps : 0 ≤ eps)
      (μ : MeasureTheory.Measure (Fin n → Point m)),
      (MeasureTheory.Measure.map (fun z : Fin n → Point m => z ⟨0, hn⟩) μ =
         ProbabilityTheory.cond (MeasureTheory.volume : MeasureTheory.Measure (Point m))
           (Metric.closedBall 0 1)) →
      (if r ≤ eps then
        (ProbabilityTheory.cond (MeasureTheory.volume : MeasureTheory.Measure (Point m))
          (Metric.closedBall 0 1)) (Metric.closedBall 0 (eps - r))
       else 0) ≤ μ {z | ApproxEvent m n k r eps z} := by
  sorry

end OMA.S_mo_363259
