import Mathlib

/-! Source: https://mathoverflow.net/questions/316313 -/

namespace OMA.S_mo_316313

open scoped BigOperators
open PowerSeries

-- Interpret each rational row in s as an element of K(s). Clearing the finitely
-- many denominators of a quotient in K(s)(t) yields a quotient in K[s,t].
noncomputable def series {K : Type*} [Field K] (row : ℕ → RatFunc K) : PowerSeries (RatFunc K) :=
  PowerSeries.mk row

def Rational {K : Type*} [Field K] (row : ℕ → RatFunc K) : Prop :=
  ∃ P Q : Polynomial (RatFunc K), Q.coeff 0 ≠ 0 ∧
    (Q : PowerSeries (RatFunc K)) * series row = (P : PowerSeries (RatFunc K))

/-- A series with rational rows in s is bivariate rational exactly when the rows eventually satisfy a fixed finite linear recurrence over the rational function field in s. -/
theorem main : ∀ (K : Type) [Field K] (row : ℕ → RatFunc K),
    Rational row ↔
      ∃ (d N : ℕ) (c : ℕ → RatFunc K), d ≤ N ∧
        ∀ n ≥ N, row n = ∑ i ∈ Finset.range d, c i * row (n - (i+1)) := by sorry

end OMA.S_mo_316313
