import OMAStatements.S_oeis_a246138
import Mathlib

/-! If `a(n+1)/a(n) → L > 0` and `a` is eventually positive, then `a(n)^(1/n) → L`
(Cauchy–d'Alembert, via Cesàro on `log a(n+1) - log a(n)`), so
`a(n+1)^(1/(n+1)) / a(n)^(1/n) → L / L = 1`. `H2` is the monotonicity claims, the ratio limit and
eventual positivity of `a`; `H1` is the bridge from the ratio limit to the root-ratio limit. -/

-- Credit: @dogaozden

namespace OMA.R_oeis_a246138_R1
open OMA.S_oeis_a246138 Filter Topology

/-- Bridge: the ratio limit `9` and eventual positivity give root ratios tending to `1`. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => a (n + 1) / a n) atTop (𝓝 9) → (∀ᶠ n in atTop, 0 < a n) →
    Tendsto (fun n : ℕ => a (n + 1) ^ (1 / ((n : ℝ) + 1)) / a n ^ (1 / (n : ℝ))) atTop (𝓝 1)

/-- The two monotonicity claims, the ratio limit, and eventual positivity of `a`. -/
def H2 : Prop :=
  StrictMonoOn (fun n : ℕ => a (n + 1) / a n) {n | 4 ≤ n} ∧
    Tendsto (fun n : ℕ => a (n + 1) / a n) atTop (𝓝 9) ∧
    StrictAntiOn (fun n : ℕ => a (n + 1) ^ (1 / ((n : ℝ) + 1)) / a n ^ (1 / (n : ℝ)))
      {n | 3 ≤ n} ∧
    (∀ᶠ n in atTop, 0 < a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246138.main :=
  fun h1 h2 => ⟨h2.1, h2.2.1, h2.2.2.1, h1 h2.2.1 h2.2.2.2⟩

end OMA.R_oeis_a246138_R1
