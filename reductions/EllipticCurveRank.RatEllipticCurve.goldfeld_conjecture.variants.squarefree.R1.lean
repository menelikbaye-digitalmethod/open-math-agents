import FormalConjectures.Wikipedia.EllipticCurveRank

/-!
# Goldfeld (squarefree twists): an integer core for proportion `1/2`

The target asks that, for `r ∈ {0,1}`, the proportion of squarefree `d` with `0 < |d| ≤ H` whose twist `E^d` has
rank `r` tends to `1/2`. `H2` is the integer core (same hypotheses): for every natural `k` there is `N` with
`(k+1)·|2·#{d sqfree, rank E^d = r} - #{d sqfree}| < 2·#{d sqfree}` for all `H ≥ N`. `H1` is the bridge: the
proportion is then within `1/(k+1)` of `1/2`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_squarefree_R1

open Filter Asymptotics

/-- Bridge: the integer count bounds give the squarefree-twist proportion `→ 1/2`. -/
def H1 : Prop :=
  (∀ (E : EllipticCurveRank.RatEllipticCurve) (r : ℕ), (r = 0 ∨ r = 1) → ∀ k : ℕ, ∃ N : ℕ, ∀ H ≥ N,
      ((k : ℤ) + 1) * |2 * ((({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | Squarefree d ∧ E.twistRank d = r}).ncard : ℕ) : ℤ) - 1 * ((({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | Squarefree d}).ncard : ℕ) : ℤ)| < 2 * ((({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | Squarefree d}).ncard : ℕ) : ℤ)) →
    ∀ (E : EllipticCurveRank.RatEllipticCurve) (r : ℕ), (r = 0 ∨ r = 1) →
      Filter.Tendsto (fun H : ℕ => ((({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | Squarefree d ∧ E.twistRank d = r}).ncard : ℝ) / (({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | Squarefree d}).ncard : ℝ))) Filter.atTop (nhds (1 / 2))

/-- Integer core: for `r ∈ {0,1}` and each `k`, eventually `(k+1)|2·#{sqfree, rank = r} - #{sqfree}| < 2·#{sqfree}`. -/
def H2 : Prop :=
  ∀ (E : EllipticCurveRank.RatEllipticCurve) (r : ℕ), (r = 0 ∨ r = 1) → ∀ k : ℕ, ∃ N : ℕ, ∀ H ≥ N,
      ((k : ℤ) + 1) * |2 * ((({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | Squarefree d ∧ E.twistRank d = r}).ncard : ℕ) : ℤ) - 1 * ((({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | Squarefree d}).ncard : ℕ) : ℤ)| < 2 * ((({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | Squarefree d}).ncard : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.squarefree := fun h1 h2 => h1 h2

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_squarefree_R1
