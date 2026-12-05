import Mathlib

/-! # The analogue of difference operator in Drinfeld module theory
https://mathoverflow.net/questions/323029 -/
namespace OMA.S_mo_323029
/-- Carlitz brackets; `T` is the function-field parameter. -/
def bracket {K : Type*} [Field K] (q : ℕ) (T : K) (n : ℕ) : K := T ^ (q ^ n) - T
/-- Normalized Carlitz polynomials via the additive-polynomial recurrence. -/
def carlitz {K : Type*} [Field K] (q : ℕ) (T : K) : ℕ → K → K
  | 0 => fun z => z
  | n + 1 => fun z => ((carlitz q T n z) ^ q - carlitz q T n z) / bracket q T (n + 1)
/-- Carlitz difference dilates the argument by the parameter. -/
def difference {K : Type*} [Field K] (T : K) (f : K → K) (z : K) : K := f (T * z) - T * f z
/-- The Carlitz difference kills the first normalized polynomial and lowers
all subsequent indices, with a Frobenius twist. -/
theorem main : ∀ (K : Type) [Field K] (p r : ℕ) [Fact p.Prime] [CharP K p]
    (T : K), (∀ n : ℕ, bracket (p ^ r) T (n + 1) ≠ 0) →
    (∀ z, difference T (carlitz (p ^ r) T 0) z = 0) ∧
    (∀ n z, difference T (carlitz (p ^ r) T (n + 1)) z = (carlitz (p ^ r) T n z) ^ (p ^ r)) := by
  sorry
end OMA.S_mo_323029
