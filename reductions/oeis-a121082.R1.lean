import OMAStatements.S_oeis_a121082

/-!
# A121082: an integer core for the limit `1/8`

The target asks that `T(10ⁿ)/10ⁿ → 1/8`. `H2` is the integer core: for every natural `k` there is `N₀`
with `(k+1)·|8·T(10ⁿ) - 1·10ⁿ| < 8·10ⁿ` for all `n ≥ N₀`. `H1` is the bridge:
`|T(10ⁿ)/10ⁿ - 1/8| = |8·T(10ⁿ) - 1·10ⁿ| / (8·10ⁿ) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a121082_R1

open Filter

/-- Bridge: the integer bounds give `T(10ⁿ)/10ⁿ → 1/8`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |8 * (((OMA.S_oeis_a121082.tripleCount (10 ^ n)) : ℕ) : ℤ) - 1 * (((10 ^ n) : ℕ) : ℤ)| < 8 * (((10 ^ n) : ℕ) : ℤ)) →
    Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a121082.tripleCount (10 ^ n) : ℝ) / (10 : ℝ) ^ n) Filter.atTop (nhds (1 / 8 : ℝ))

/-- Integer core: for each `k`, eventually `(k+1)|8·T(10ⁿ) - 1·10ⁿ| < 8·10ⁿ`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |8 * (((OMA.S_oeis_a121082.tripleCount (10 ^ n)) : ℕ) : ℤ) - 1 * (((10 ^ n) : ℕ) : ℤ)| < 8 * (((10 ^ n) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a121082.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a121082_R1
