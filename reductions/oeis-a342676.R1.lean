import OMAStatements.S_oeis_a342676

/-!
# A342676 (lunar primes): an integer core for the limit `9/10`

The target asks that `a(n)/n → 9/10`. `H2` is the integer core: for every natural `k` there is `N`
with `(k+1)·|10·a(n) - 9·n| < 10·n` for all `n ≥ N`. `H1` is the bridge:
`|a(n)/n - 9/10| = |10·a(n) - 9·n| / (10·n) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a342676_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `a(n)/n → 9/10`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |10 * (((OMA.S_oeis_a342676.a n) : ℕ) : ℤ) - 9 * (((n) : ℕ) : ℤ)| < 10 * (((n) : ℕ) : ℤ)) →
    Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a342676.a n : ℝ) / n) Filter.atTop (nhds (9 / 10))

/-- Integer core: for each `k`, eventually `(k+1)|10·a(n) - 9·n| < 10·n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |10 * (((OMA.S_oeis_a342676.a n) : ℕ) : ℤ) - 9 * (((n) : ℕ) : ℤ)| < 10 * (((n) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342676.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a342676_R1
