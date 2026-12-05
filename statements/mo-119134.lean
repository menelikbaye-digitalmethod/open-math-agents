import Mathlib

/-!
# Irrational limiting probabilities for independent coin flips

Source: https://mathoverflow.net/questions/119134
Credit: @ashikul

Start with m + r heads and m - r tails. Independently flip each of the 2m
coins with probability 1/(2m). For fixed r and s, the experiment is feasible
once m ≥ r + s. The event is a net gain of s heads.
-/

namespace OMA.S_mo_119134

open Filter
open scoped Topology

/-- For feasible m, sum over k heads and k + s tails flipped. -/
noncomputable def netGainProbability (m r s : ℕ) : ℝ :=
  let p : ℝ := 1 / (2 * (m : ℝ))
  ∑ k ∈ Finset.range (m - r - s + 1),
    ((m + r).choose k : ℝ) * ((m - r).choose (k + s) : ℝ) *
      p ^ (2 * k + s) * (1 - p) ^ (2 * m - (2 * k + s))

/-- For each fixed initial offset and net gain, the probability has an irrational limit. -/
theorem main : ∀ r s : ℕ, ∃ h : ℝ,
    Tendsto (fun m => netGainProbability m r s) atTop (𝓝 h) ∧ Irrational h := by
  sorry

end OMA.S_mo_119134
