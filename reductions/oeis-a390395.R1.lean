import OMAStatements.S_oeis_a390395

/-!
# A390395 (reciprocal-free subsets): an integer core for the limit `1/2`

The target asks that `a(n)/n → 1/2`. `H2` is the integer core: for every natural `k` there is `N`
with `(k+1)·|2·a(n) - 1·n| < 2·n` for all `n ≥ N`. `H1` is the bridge:
`|a(n)/n - 1/2| = |2·a(n) - 1·n| / (2·n) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a390395_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `a(n)/n → 1/2`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |2 * (((OMA.S_oeis_a390395.a n) : ℕ) : ℤ) - 1 * (((n) : ℕ) : ℤ)| < 2 * (((n) : ℕ) : ℤ)) →
    Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a390395.a n : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2))

/-- Integer core: for each `k`, eventually `(k+1)|2·a(n) - 1·n| < 2·n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |2 * (((OMA.S_oeis_a390395.a n) : ℕ) : ℤ) - 1 * (((n) : ℕ) : ℤ)| < 2 * (((n) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390395.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a390395_R1
