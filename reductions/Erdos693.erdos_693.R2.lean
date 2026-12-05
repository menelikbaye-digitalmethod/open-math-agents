import FormalConjectures.ErdosProblems.«693»

/-!
# Erdős Problem 693: an integer core for `max gap ≤ (log n)^{O(1)}`

The target bounds the gaps of `divisorWindowSet k n` by the real power `(Real.log n)^C`.
`H2` is the integer core with the binary logarithm `Nat.log 2 n` in place of `Real.log n`:
some `C` bounds every gap `y - x` by `(Nat.log 2 n)^C` for all large `n`, for every `k ≥ 2`.
`H1` is the bridge: `Nat.log 2 n ≤ Real.log n / Real.log 2 ≤ (Real.log n)^2` once `n ≥ 8`, so the
exponent `2C` works for the real statement.
-/

-- Credit: @dogaozden

open Filter

namespace OMA.R_Erdos693_erdos_693_R2

/-- Bridge: a `Nat.log 2` power bound on the gaps gives the `Real.log` power bound. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ k ≥ 2, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : ℕ,
      Erdos693.ConsecutiveIn (Erdos693.divisorWindowSet k n) x y → y - x ≤ (Nat.log 2 n) ^ C) →
    ∃ C : ℕ, ∀ k ≥ 2, ∀ᶠ n in atTop,
      Erdos693.MaxGapAtMost (Erdos693.divisorWindowSet k n) ((Real.log (n : ℝ)) ^ C)

/-- Integer core: some `C` bounds every gap by `(Nat.log 2 n)^C` for large `n`, for all `k ≥ 2`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ k ≥ 2, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : ℕ,
    Erdos693.ConsecutiveIn (Erdos693.divisorWindowSet k n) x y → y - x ≤ (Nat.log 2 n) ^ C

theorem main : H1 → H2 → type_of% @Erdos693.erdos_693 := fun h1 h2 => h1 h2

end OMA.R_Erdos693_erdos_693_R2
