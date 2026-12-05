import FormalConjectures.Wikipedia.GapConjecture

/-!
# Gap conjecture: an integer core with base-3 logarithms

The target bound `exp(√n) ≤ γ(C n)` uses the real exponential and square root. `H2` is the integer
core: `n ≤ (log₃ γ(C n))^2` eventually, with `log₃ = Nat.log 3`. `H1` is the bridge: square roots
give `√n ≤ log₃ γ(C n)`, and `3^(log₃ g) ≤ g` with `log 3 > 1` gives `log₃ g ≤ log g`, so
`exp(√n) ≤ exp(log g) = g` (here `g ≥ 3` because `log₃ g ≥ 1` for `n ≥ 1`).
-/

-- Credit: @dogaozden

namespace OMA.R_GapConjecture_gap_conjecture_R2

open Filter GromovPolynomialGrowth

/-- Bridge: the base-3 logarithm integer bound gives the real `exp(√n)` bound. -/
def H1 : Prop :=
  (∀ (G : Type) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
      HasSuperPolynomialGrowth G →
      ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, n ≤ Nat.log 3 (GrowthFunction S (C * n)) ^ 2) →
    ∀ (G : Type) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
      HasSuperPolynomialGrowth G →
      ∃ C : ℕ, 0 < C ∧
        ∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt (n : ℝ)) ≤
          (GrowthFunction S (C * n) : ℝ)

/-- Integer core: eventually `n ≤ (log₃ γ(C n))^2`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
    HasSuperPolynomialGrowth G →
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, n ≤ Nat.log 3 (GrowthFunction S (C * n)) ^ 2

theorem main : H1 → H2 → type_of% @GapConjecture.gap_conjecture := fun h1 h2 => h1 h2

end OMA.R_GapConjecture_gap_conjecture_R2
