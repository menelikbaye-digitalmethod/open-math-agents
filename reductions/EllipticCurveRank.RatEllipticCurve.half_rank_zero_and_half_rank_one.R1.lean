import FormalConjectures.Wikipedia.EllipticCurveRank

/-!
# Elliptic curves, half rank 0 / half rank 1: an integer core

The target asks that, for `r ∈ {0,1}`, the proportion of curves of naive height `≤ H` with rank `r` tends to `1/2`.
`H2` is the integer core (same hypothesis on `r`): for every natural `k` there is `N` with
`(k+1)·|2·#{E : ht ≤ H, rank E = r} - #{E : ht ≤ H}| < 2·#{E : ht ≤ H}` for all `H ≥ N`. `H1` is the bridge:
the proportion is then within `1/(k+1)` of `1/2`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1

open Filter Asymptotics

/-- Bridge: the integer count bounds give the proportion `→ 1/2`. -/
def H1 : Prop :=
  (∀ r : ℕ, (r = 0 ∨ r = 1) → ∀ k : ℕ, ∃ N : ℕ, ∀ H ≥ N,
      ((k : ℤ) + 1) * |2 * ((({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | E.rank = r}).ncard : ℕ) : ℤ) - 1 * (((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℕ) : ℤ)| < 2 * (((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℕ) : ℤ)) →
    ∀ r : ℕ, (r = 0 ∨ r = 1) →
      Filter.Tendsto (fun H : ℕ => ((({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | E.rank = r}).ncard : ℝ) / ((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ))) Filter.atTop (nhds (1 / 2))

/-- Integer core: for `r ∈ {0,1}` and each `k`, eventually `(k+1)|2·#{rank = r} - #{all}| < 2·#{all}` at height `H`. -/
def H2 : Prop :=
  ∀ r : ℕ, (r = 0 ∨ r = 1) → ∀ k : ℕ, ∃ N : ℕ, ∀ H ≥ N,
      ((k : ℤ) + 1) * |2 * ((({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | E.rank = r}).ncard : ℕ) : ℤ) - 1 * (((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℕ) : ℤ)| < 2 * (((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.half_rank_zero_and_half_rank_one := fun h1 h2 => h1 h2

end OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1
