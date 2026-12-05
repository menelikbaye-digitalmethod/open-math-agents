import Mathlib

/-!
# Gradient of the smoothed discrete total variation

Mickael Bestard, Emmanuel Franck, Laurent Navoret, and Yannick Privat,
*Optimal scenario for road evacuation in an urban environment*,
Section 4.1, coordinate gradient of the smoothed discrete TV in equation (19).
https://arxiv.org/abs/2310.15359

The partial derivative at a road and time sample adds the contribution of the
preceding difference and subtracts that of the following difference. At either
endpoint only the incident difference contributes. Time samples are indexed
from zero through n, so there are n successive differences per road.
-/

namespace OMA.S_arxiv_2310_15359

noncomputable def smoothAbs (ν x : ℝ) : ℝ := Real.sqrt (x ^ 2 + ν ^ 2)

noncomputable def smoothSlope (ν x : ℝ) : ℝ := x / smoothAbs ν x

noncomputable def totalVariation {R : Type*} [Fintype R]
    (n : ℕ) (ν : ℝ) (u : R → ℕ → ℝ) : ℝ :=
  ∑ r, ∑ j ∈ Finset.range n, smoothAbs ν (u r (j + 1) - u r j)

theorem main : ∀ {R : Type*} [Fintype R] [DecidableEq R]
    (n : ℕ) (ν : ℝ) (hν : 0 < ν) (u : R → ℕ → ℝ) (r₀ : R)
    (k : ℕ) (hk : k ≤ n),
    HasDerivAt
      (fun t ↦ totalVariation n ν (fun r j ↦ u r j + if r = r₀ ∧ j = k then t else 0))
      ((if 0 < k then smoothSlope ν (u r₀ k - u r₀ (k - 1)) else 0) -
        (if k < n then smoothSlope ν (u r₀ (k + 1) - u r₀ k) else 0)) 0 := by
  sorry

end OMA.S_arxiv_2310_15359
