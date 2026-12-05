import OMAStatements.S_oeis_a201560

/-!
# Reduction R1 for oeis-a201560

`a n = 0` is the Giuga condition `n ∣ 1 + ∑_{m=1}^{n-1} m ^ (n - 1)`. The case `n = 1` is
allowed by the statement; for `n > 1` split by whether `n` is squarefree. `H1`
(non-squarefree `n` never satisfy it) is the classical easy half, since modulo a prime `p`
with `p ^ 2 ∣ n` the sum vanishes. `H2` is the squarefree case, the open core of Giuga's
conjecture.
-/

namespace OMA.R_oeis_a201560_R1

open OMA.S_oeis_a201560

/-- Non-squarefree `n > 1` never satisfy the condition. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ Squarefree n → a n ≠ 0

/-- The squarefree case. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → a n = 0 → n.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a201560.main := by
  intro h1 h2 n hn ha
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · right
    by_cases hsq : Squarefree n
    · exact h2 n hn1 hsq ha
    · exact absurd ha (h1 n hn1 hsq)
  · left; omega

end OMA.R_oeis_a201560_R1
