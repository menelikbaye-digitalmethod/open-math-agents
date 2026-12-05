import Mathlib

/-!
# No finite lower-confidence bound for the information-projection log score

Alex Appel, MathOverflow 474241, https://mathoverflow.net/questions/474241.
The closed convex alternative on three atoms is the line segment consisting of
`(r,r,1-2*r)` with `0 ≤ r ≤ 1/2`. The true alternative distribution is its
endpoint `(1/2,1/2,0)`. At T=1 the infimum squared Hellinger distance stays
fixed, yet the log score on the first atom, of probability 1/2, falls below
any proposed finite threshold. Thus not even confidence 3/4 is possible.
The null has strictly positive probabilities `(u,v,w)`. We use the source's
unnormalized squared Hellinger distance `2 - 2 * affinity` and `0 log 0 = 0`.
-/

namespace OMA.S_mo_474241

noncomputable def kl (u v w r : ℝ) : ℝ :=
  r * Real.log (r / u) + r * Real.log (r / v) +
    (1 - 2*r) * Real.log ((1 - 2*r) / w)

noncomputable def hell (u v w r : ℝ) : ℝ :=
  2 - 2 * ((Real.sqrt u + Real.sqrt v) * Real.sqrt r +
    Real.sqrt w * Real.sqrt (1 - 2*r))

theorem main : ∀ L : ℝ, ∃ u v w m : ℝ,
    0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧ m ∈ Set.Icc (0:ℝ) (1/2) ∧
    (∀ r ∈ Set.Icc (0:ℝ) (1/2), kl u v w m ≤ kl u v w r) ∧
    IsLeast (hell u v w '' Set.Icc (0:ℝ) (1/2)) (2 - 2 * Real.sqrt (7/8)) ∧
    Real.log (m / u) < L := by
  sorry

end OMA.S_mo_474241
