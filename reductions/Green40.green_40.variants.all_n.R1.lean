import FormalConjectures.GreensOpenProblems.«40»

/-!
# Green Problem 40 (all `n`): an integer core for `f_all(r) → ∞`

`f_all(r)` is the `limsup` over `n` of the minimal covering density `|V| |H(r)| / 2ⁿ` over covering
subspaces `V ≤ 𝔽₂ⁿ`, valued in `ℝ≥0∞`. `H2` is the integer core: for every `M` there is `R` such
that for each `r ≥ R` there are arbitrarily large `n` for which every covering subspace satisfies
`M · 2ⁿ ≤ |V| · |H(r)|`. `H1` is the bridge: the bound passes through the `⨅` and the `ℝ≥0∞`
division to `minDensity n r ≥ M` frequently, hence `limsup ≥ M`, and `ENNReal.tendsto_nhds_top`
gives `f_all → ⊤`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green40_green_40_variants_all_n_R1

open Filter Topology

/-- Bridge: the frequent integer covering bound implies `f_all(r) → ∞` in `ℝ≥0∞`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ R : ℕ, ∀ r ≥ R, ∀ N : ℕ, ∃ n ≥ N, ∀ V : Submodule (ZMod 2) (Fin n → ZMod 2),
      Green40.IsCoveringSubspace n r V → M * 2 ^ n ≤ Nat.card V * Nat.card (Green40.hammingBall n r)) →
    Tendsto Green40.f_all atTop (𝓝 ⊤)

/-- Integer core: for arbitrarily large `n`, covering subspaces have `|V| |H(r)| ≥ M 2ⁿ`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ R : ℕ, ∀ r ≥ R, ∀ N : ℕ, ∃ n ≥ N, ∀ V : Submodule (ZMod 2) (Fin n → ZMod 2),
    Green40.IsCoveringSubspace n r V → M * 2 ^ n ≤ Nat.card V * Nat.card (Green40.hammingBall n r)

theorem main : H1 → H2 → type_of% @Green40.green_40.variants.all_n :=
  fun h1 h2 => h1 h2

end OMA.R_Green40_green_40_variants_all_n_R1
