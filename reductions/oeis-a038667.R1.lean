import OMAStatements.S_oeis_a038667

/-!
# A038667: an integer core for `b(n)/a(n)` near `1` infinitely often

The target asks that for every `ε > 0` and `N` some `n ≥ max(N, 2)` has `|b(n)/a(n) - 1| < ε`. `H2` is the integer
core: for all naturals `k, N` some `n ≥ max(N, 2)` has `(k+1)·|b(n) - a(n)| < a(n)`. `H1` is the bridge:
`|b(n)/a(n) - 1| = |b(n) - a(n)|/a(n) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a038667_R1

open Filter Asymptotics

/-- Bridge: the integer bounds `(k+1)|b(n) - a(n)| < a(n)` give `|b(n)/a(n) - 1| < ε`. -/
def H1 : Prop :=
  (∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      ((k : ℤ) + 1) * |1 * ((OMA.S_oeis_a038667.b n : ℕ) : ℤ) - 1 * ((OMA.S_oeis_a038667.a n : ℕ) : ℤ)| < 1 * ((OMA.S_oeis_a038667.a n : ℕ) : ℤ)) →
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      |(OMA.S_oeis_a038667.b n : ℝ) / (OMA.S_oeis_a038667.a n : ℝ) - 1| < ε

/-- Integer core: for all `k, N`, some `n ≥ max(N,2)` with `(k+1)|b(n) - a(n)| < a(n)`. -/
def H2 : Prop :=
  ∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      ((k : ℤ) + 1) * |1 * ((OMA.S_oeis_a038667.b n : ℕ) : ℤ) - 1 * ((OMA.S_oeis_a038667.a n : ℕ) : ℤ)| < 1 * ((OMA.S_oeis_a038667.a n : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a038667.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a038667_R1
