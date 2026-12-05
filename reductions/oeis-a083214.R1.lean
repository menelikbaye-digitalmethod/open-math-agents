import OMAStatements.S_oeis_a083214

/-!
# A083214: an integer core for `a(n) = 3n + o(n)`

The target asks that `a(n) - 3n = o(n)` over the reals. `H2` is the integer core: for every `m ≥ 1`,
eventually `m a(n) ≤ (3m + 1) n` and `3 m n ≤ m a(n) + n` (all natural), that is `|a(n) - 3n| ≤ n / m`.
`H1` is the bridge: given `c > 0`, pick `m` with `1/m < c`; then `|a(n) - 3n| ≤ n/m ≤ c n` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a083214_R1

open Filter Asymptotics

/-- Bridge: the two-sided integer bounds for every `m ≥ 1` give `a(n) - 3n = o(n)`. -/
def H1 : Prop :=
  (∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      m * OMA.S_oeis_a083214.a n ≤ (3 * m + 1) * n ∧ 3 * m * n ≤ m * OMA.S_oeis_a083214.a n + n) →
    (fun n : ℕ => (OMA.S_oeis_a083214.a n : ℝ) - 3 * n) =o[Filter.atTop] (fun n : ℕ => (n : ℝ))

/-- Integer core: for every `m ≥ 1`, eventually `m a(n) ≤ (3m + 1) n` and `3 m n ≤ m a(n) + n`. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      m * OMA.S_oeis_a083214.a n ≤ (3 * m + 1) * n ∧ 3 * m * n ≤ m * OMA.S_oeis_a083214.a n + n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083214.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a083214_R1
