import OMAStatements.S_mo_195250

/-!
# MathOverflow 195250: an integer core with `Nat.log 3`

The statement asks for `a > 0` such that for every `N ≥ 2` some `1 ≤ j ≤ a log N` has an odd number
of primes in `[jN, (j+1)N]`. `H2` is the integer core: a natural `A ≥ 1` with `j ≤ A (log₃ N + 1)`,
where `log₃ = Nat.log 3`. `H1` is the bridge: `N < 3^(log₃ N + 1)` gives
`log₃ N + 1 < log N / log 3 + 1 ≤ log N / log 3 + log N / log 2` (as `log N ≥ log 2`), so
`a = A (1/log 3 + 1/log 2)` works.
-/

-- Credit: @dogaozden

namespace OMA.R_mo_195250_R1

open OMA.S_mo_195250

/-- Integer core: a natural `A ≥ 1` with a witness `1 ≤ j ≤ A (Nat.log 3 N + 1)`. -/
def H2 : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ A * (Nat.log 3 N + 1) ∧ Odd (primesIn (j * N) ((j + 1) * N))

/-- Bridge: the `Nat.log 3` bound gives the natural-logarithm bound. -/
def H1 : Prop :=
  (∃ A : ℕ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ A * (Nat.log 3 N + 1) ∧ Odd (primesIn (j * N) ((j + 1) * N))) →
  ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, 2 ≤ N →
    ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ a * Real.log N ∧ Odd (primesIn (j * N) ((j + 1) * N))

theorem main : H1 → H2 → type_of% @OMA.S_mo_195250.main := fun h1 h2 => h1 h2

end OMA.R_mo_195250_R1
