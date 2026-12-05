import FormalConjectures.Wikipedia.CramerConjecture

/-!
# Cramér's conjecture: an integer core with binary logarithms

The target is a real big-O bound `p_{n+1} - p_n = O((log p_n)^2)` with the natural logarithm.
`H2` is the integer core: integers `C, N` with `p_{n+1} - p_n ≤ C (log₂ p_n)^2` for `n ≥ N`,
where `log₂ = Nat.log 2`. `H1` is the bridge: `2^(log₂ p) ≤ p` gives `log₂ p · log 2 ≤ log p`,
and `log 2 > 1/2` gives `log₂ p ≤ 2 log p`, so the big-O constant `4C` works.
-/

-- Credit: @dogaozden

namespace OMA.R_CramerConjecture_cramer_conjecture_R2

open scoped Asymptotics

/-- Bridge: the binary-logarithm integer bound gives the real big-O bound. -/
def H1 : Prop :=
  (∃ C N : ℕ, ∀ n : ℕ, N ≤ n → primeGap n ≤ C * Nat.log 2 (Nat.nth Nat.Prime n) ^ 2) →
    (fun n : ℕ => (primeGap n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (Nat.nth Nat.Prime n)) ^ 2)

/-- Integer core: `p_{n+1} - p_n ≤ C (log₂ p_n)^2` for large `n`. -/
def H2 : Prop :=
  ∃ C N : ℕ, ∀ n : ℕ, N ≤ n → primeGap n ≤ C * Nat.log 2 (Nat.nth Nat.Prime n) ^ 2

theorem main : H1 → H2 → type_of% @CramerConjecture.cramer_conjecture := fun h1 h2 => h1 h2

end OMA.R_CramerConjecture_cramer_conjecture_R2
