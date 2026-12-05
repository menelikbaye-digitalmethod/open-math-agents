import Mathlib

/-!
# A275322: Decimal expansion of AGM(1, sqrt(2))^2/Pi.

Source: https://oeis.org/A275322
Credit: @marcusbuffett

The constant of this entry is C = agm(1, sqrt 2)^2 / Pi = 0.4569465810..., where agm is the
arithmetic-geometric mean (Mathlib's `NNReal.agm`). The entry records the conjecture:
  Conjecture: Equals Product_{n odd} (n/(n+2) if n == 1 (mod 4), (n+2)/n otherwise)
  = (1/3) * (5/3) * (5/7) * (9/7) * (9/11) * (13/11) * (13/15) * (17/15) * ...

Formalization notes.
* The k-th factor (k = 0, 1, 2, ...) belongs to the odd number n = 2k + 1: it is n / (n + 2)
  when n ≡ 1 (mod 4) and (n + 2) / n otherwise, giving 1/3, 5/3, 5/7, 9/7, ... as listed.
* The infinite product is read as the limit of its partial products taken one factor at a time,
  in the order listed.
-/

namespace OMA.S_oeis_a275322

open Filter Topology

/-- A275322: agm(1, sqrt 2)^2 / Pi. -/
noncomputable def C : ℝ := (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) ^ 2 / Real.pi

/-- The factor of the product belonging to the odd number n = 2k + 1. -/
noncomputable def factor (k : ℕ) : ℝ :=
  if (2 * k + 1) % 4 = 1 then ((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 3 : ℕ) : ℝ)
  else ((2 * k + 3 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)

/-- The conjectured product for agm(1, sqrt 2)^2 / Pi. -/
theorem main :
    Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, factor k) atTop (𝓝 C) := by
  sorry

end OMA.S_oeis_a275322
