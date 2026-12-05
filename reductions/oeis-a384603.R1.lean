import OMAStatements.S_oeis_a384603

/-!
# A384603: an integer core for the limit `1/3`

The target asks that `n/π(a(n)) → 1/3`. `H2` is the integer core: for every natural `k` there is `N₀`
with `(k+1)·|3·n - 1·π(a(n))| < 3·π(a(n))` for all `n ≥ N₀`. `H1` is the bridge:
`|n/π(a(n)) - 1/3| = |3·n - 1·π(a(n))| / (3·π(a(n))) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a384603_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `n/π(a(n)) → 1/3`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |3 * (((n) : ℕ) : ℤ) - 1 * (((Nat.primeCounting (OMA.S_oeis_a384603.a n)) : ℕ) : ℤ)| < 3 * (((Nat.primeCounting (OMA.S_oeis_a384603.a n)) : ℕ) : ℤ)) →
    Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Nat.primeCounting (OMA.S_oeis_a384603.a n) : ℝ)) Filter.atTop (nhds (1 / 3 : ℝ))

/-- Integer core: for each `k`, eventually `(k+1)|3·n - 1·π(a(n))| < 3·π(a(n))`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |3 * (((n) : ℕ) : ℤ) - 1 * (((Nat.primeCounting (OMA.S_oeis_a384603.a n)) : ℕ) : ℤ)| < 3 * (((Nat.primeCounting (OMA.S_oeis_a384603.a n)) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a384603.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a384603_R1
