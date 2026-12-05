import OMAStatements.S_oeis_a306521

/-!
# A306521: an integer core for the limit `1/4`

The target asks that `e(n)/n → 1/4`. `H2` is the integer core: for every natural `k` there is `N₀`
with `(k+1)·|4·e(n) - 1·n| < 4·n` for all `n ≥ N₀`. `H1` is the bridge:
`|e(n)/n - 1/4| = |4·e(n) - 1·n| / (4·n) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a306521_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `e(n)/n → 1/4`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |4 * (((OMA.S_oeis_a306521.e n) : ℕ) : ℤ) - 1 * (((n) : ℕ) : ℤ)| < 4 * (((n) : ℕ) : ℤ)) →
    Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a306521.e n : ℝ) / n) Filter.atTop (nhds (1 / 4))

/-- Integer core: for each `k`, eventually `(k+1)|4·e(n) - 1·n| < 4·n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |4 * (((OMA.S_oeis_a306521.e n) : ℕ) : ℤ) - 1 * (((n) : ℕ) : ℤ)| < 4 * (((n) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306521.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a306521_R1
