import FormalConjectures.ErdosProblems.«463»

/-!
# Erdős Problem 463: a quantifier core without the growth function

The target asks for `f → ∞` such that for all large `n` some composite `m` has
`n + f(n) < m < n + p(m)` (`p(m)` the least prime factor). `H2` is the core with no function: for
every natural `M`, for all large `n`, some composite `m` has `n + M < m < n + p(m)`. `H1` is the
bridge, a diagonal construction: with `N(M)` the thresholds of the core, `f(n)` is the largest
`M ≤ n` with `N(M') ≤ n` for all `M' ≤ M` (`Nat.findGreatest`); it tends to infinity, and for
`n ≥ N(0)` the core applies at `M = f(n)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos463_erdos_463_R2

open Filter

/-- Bridge: the core for every fixed `M` gives a growth function `f → ∞`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ m, m.Composite ∧ n + M < m ∧ m < n + m.minFac) →
    ∃ (f : ℕ → ℕ) (_ : Tendsto f atTop atTop),
      ∀ᶠ n in atTop,
        ∃ m, m.Composite ∧
          n + f n < m ∧ m < n + m.minFac

/-- Core: for every `M`, eventually some composite `m` has `n + M < m < n + p(m)`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ m, m.Composite ∧ n + M < m ∧ m < n + m.minFac

theorem main : H1 → H2 → type_of% @Erdos463.erdos_463 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos463_erdos_463_R2
