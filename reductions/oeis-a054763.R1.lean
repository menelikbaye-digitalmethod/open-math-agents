import OMAStatements.S_oeis_a054763

/-!
# A054763 (density of zeros): an integer core for the limit `1/2`

The target asks that `Z(N)/N → 1/2`. `H2` is the integer core: for every natural `k` there is `N₀`
with `(k+1)·|2·Z(N) - 1·N| < 2·N` for all `N ≥ N₀`. `H1` is the bridge:
`|Z(N)/N - 1/2| = |2·Z(N) - 1·N| / (2·N) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a054763_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `Z(N)/N → 1/2`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * (((((Finset.Icc 1 N).filter (fun k => OMA.S_oeis_a054763.a k = 0)).card) : ℕ) : ℤ) - 1 * (((N) : ℕ) : ℤ)| < 2 * (((N) : ℕ) : ℤ)) →
    Filter.Tendsto (fun N : ℕ => (((((Finset.Icc 1 N).filter (fun k => OMA.S_oeis_a054763.a k = 0)).card : ℕ) : ℝ) / (N : ℝ))) Filter.atTop (nhds (1 / 2))

/-- Integer core: for each `k`, eventually `(k+1)|2·Z(N) - 1·N| < 2·N`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * (((((Finset.Icc 1 N).filter (fun k => OMA.S_oeis_a054763.a k = 0)).card) : ℕ) : ℤ) - 1 * (((N) : ℕ) : ℤ)| < 2 * (((N) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054763.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a054763_R1
