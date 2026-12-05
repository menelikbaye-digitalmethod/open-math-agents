import FormalConjectures.Wikipedia.EllipticCurveRank

/-!
# Elliptic curves of rank ≥ 21: an integer core for `#{E : ht(E) ≤ H, rank ≥ 21} ≤ H^{o(1)}`

The target asks for a real exponent function `f → 0` with `c(H) ≤ H^{f(H)}` for all `H > 1`, where
`c(H)` counts curves of naïve height `≤ H` and rank `≥ 21`. `H2` is the integer core: for every
`j`, eventually `c(H)^{j+1} ≤ H`. `H1` is the bridge: take `f(H) = log c(H) / log H`; then
`H^{f(H)} = c(H)` whenever `c(H) ≥ 1` (and `c(H) = 0 ≤ H^{f(H)}` otherwise), and the integer
bounds give `0 ≤ f(H) ≤ 1/(j+1)` eventually for every `j`, i.e. `f → 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open scoped Topology
open Filter (atTop)

/-- Bridge: eventual integer bounds `c(H)^{j+1} ≤ H` for every `j` give `c(H) ≤ H^{o(1)}`. -/
def H1 : Prop :=
  (∀ j : ℕ, ∃ H₀ : ℕ, ∀ H ≥ H₀, {E ∈ heightLE H | 21 ≤ E.rank}.ncard ^ (j + 1) ≤ H) →
    ∃ f : ℕ → ℝ, atTop.Tendsto f (𝓝 0) ∧
      ∀ H : ℕ, 1 < H → {E ∈ heightLE H | 21 ≤ E.rank}.ncard ≤ (H : ℝ) ^ f H

/-- Integer core: `c(H)^{j+1} ≤ H` eventually, for every `j`. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ H₀ : ℕ, ∀ H ≥ H₀, {E ∈ heightLE H | 21 ≤ E.rank}.ncard ^ (j + 1) ≤ H

theorem main : H1 → H2 →
    type_of% @EllipticCurveRank.RatEllipticCurve.twentyone_le_rank_height_count_asymptotic :=
  fun h1 h2 => h1 h2

end OMA.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1
