import OMAStatements.S_oeis_a355187

/-!
# A355187: an integer core for the limit `15/16`

The target asks that `a(n)/10ⁿ → 15/16`. `H2` is the integer core: for every natural `k` there is `N₀`
with `(k+1)·|16·a(n) - 15·10ⁿ| < 16·10ⁿ` for all `n ≥ N₀`. `H1` is the bridge:
`|a(n)/10ⁿ - 15/16| = |16·a(n) - 15·10ⁿ| / (16·10ⁿ) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a355187_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `a(n)/10ⁿ → 15/16`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |16 * (((OMA.S_oeis_a355187.a n) : ℕ) : ℤ) - 15 * (((10 ^ n) : ℕ) : ℤ)| < 16 * (((10 ^ n) : ℕ) : ℤ)) →
    Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a355187.a n : ℝ) / (10 : ℝ) ^ n) Filter.atTop (nhds (15 / 16))

/-- Integer core: for each `k`, eventually `(k+1)|16·a(n) - 15·10ⁿ| < 16·10ⁿ`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |16 * (((OMA.S_oeis_a355187.a n) : ℕ) : ℤ) - 15 * (((10 ^ n) : ℕ) : ℤ)| < 16 * (((10 ^ n) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355187.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a355187_R1
