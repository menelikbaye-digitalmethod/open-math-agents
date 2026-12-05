import OMAStatements.S_oeis_a337455

/-!
# A337455: an eventual natural-constant core

The target asks for a real `C` with `a(n) ≤ C·n` for all `n ≥ 1`. `H2` is the eventual natural core: naturals
`C, N` with `a(n) ≤ C·n` for all `n ≥ N`. `H1` is the bridge: take `C' = C + M` with `M = max_{n<N} a(n)`; for
`n ≥ N` use `H2`, and for `1 ≤ n < N` use `a(n) ≤ M ≤ M·n`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a337455_R1

open Filter Asymptotics

/-- Bridge: an eventual natural bound `a(n) ≤ C·n` extends to all `n ≥ 1` with `C + max_{n<N} a(n)`. -/
def H1 : Prop :=
  (∃ C N : ℕ, ∀ n ≥ N, OMA.S_oeis_a337455.a n ≤ C * n) →
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (OMA.S_oeis_a337455.a n : ℝ) ≤ C * (n : ℝ)

/-- Eventual natural core: naturals `C, N` with `a(n) ≤ C·n` for `n ≥ N`. -/
def H2 : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, OMA.S_oeis_a337455.a n ≤ C * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337455.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a337455_R1
