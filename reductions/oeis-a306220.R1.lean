import OMAStatements.S_oeis_a306220

/-!
# OEIS A306220: an integer core

The statement says `log a(n) / log n → 0`, that is `a(n) = n^(o(1))`. `H2` is the integer core:
for every `k ≥ 1`, eventually `a(n)^k ≤ n`. `H1` is the bridge: for `a(n) ≥ 1` the core gives
`0 ≤ log a(n) ≤ (log n) / k`, for `a(n) = 0` the ratio is `0`, and `1/k` can be taken below any
`ε > 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a306220_R1

open OMA.S_oeis_a306220

/-- Integer core: for every `k ≥ 1`, eventually `a(n)^k ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in Filter.atTop, a n ^ k ≤ n

/-- Bridge: the integer core gives `log a(n) / log n → 0`. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in Filter.atTop, a n ^ k ≤ n) →
  Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306220.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a306220_R1
