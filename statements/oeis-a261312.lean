import Mathlib

/-!
# OEIS A261312: Positive natural density of indices avoiding prime Fibonacci divisors

Source: https://oeis.org/A261312

We formalize the positivity and existence assertion in the conjectured
density of about 0.229. The decimal approximation gives no exact value.
-/

namespace OMA.S_oeis_a261312

/-- An index belongs to A261312 if no prime Fibonacci number divides its Fibonacci number. -/
def IsTerm (n : ℕ) : Prop :=
  0 < n ∧ ∀ k : ℕ, (Nat.fib k).Prime → ¬ Nat.fib k ∣ Nat.fib n

/-- Count terms in [1, B] and divide by B. -/
noncomputable def proportion (B : ℕ) : ℝ :=
  ((Set.ncard {n : ℕ | n ≤ B ∧ IsTerm n} : ℝ) / (B : ℝ))

theorem main : ∃ density : ℝ, 0 < density ∧
    Filter.Tendsto proportion Filter.atTop (nhds density) := by
  sorry

end OMA.S_oeis_a261312
