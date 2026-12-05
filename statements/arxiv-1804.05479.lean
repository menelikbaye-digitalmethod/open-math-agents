import Mathlib

/-!
# Conditional Brownian exit means are even in the drift

Philip A. Ernst, L. C. G. Rogers, and Quan Zhou, *When is it best to follow
the leader?*, Section 5, the remark following Lemma 1.
https://arxiv.org/abs/1804.05479

For a Brownian motion started strictly between its two exit boundaries,
the paper gives closed expressions for the mean exit times conditional
on each exit side. Both expressions are invariant under reversing the
nonzero drift at fixed variance. Here rho is the drift divided by the
positive variance parameter.
-/

namespace OMA.S_arxiv_1804_05479

noncomputable def exitRatio (rho u v : ℝ) : ℝ :=
  Real.exp (-2 * rho * u) / (Real.exp (-2 * rho * v) - Real.exp (-2 * rho * u))

noncomputable def upperMean (x a b drift variance : ℝ) : ℝ :=
  (1 / drift) * ((a - x) + 2 * (a - b) * exitRatio (drift / variance) a b
    - 2 * (x - b) * exitRatio (drift / variance) x b)

noncomputable def lowerMean (x a b drift variance : ℝ) : ℝ :=
  (1 / drift) * ((x - b) + 2 * (a - b) * exitRatio (drift / variance) a b
    - 2 * (a - x) * exitRatio (drift / variance) a x)

theorem main : ∀ (x a b drift variance : ℝ),
    b < x → x < a → drift ≠ 0 → 0 < variance →
    upperMean x a b drift variance = upperMean x a b (-drift) variance ∧
    lowerMean x a b drift variance = lowerMean x a b (-drift) variance := by
  sorry

end OMA.S_arxiv_1804_05479
