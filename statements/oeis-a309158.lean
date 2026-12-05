import Mathlib

/-!
# OEIS A309158: Prime cutoffs which realize all even differences

Source: https://oeis.org/A309158

The source starts at the second prime. The cutoff is the smallest
larger prime for which the closed interval contains witnesses for
every required even difference.
-/

namespace OMA.S_oeis_a309158

noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

def AdmissibleCutoff (p m : ℕ) : Prop :=
  p < m ∧ m.Prime ∧ ∀ d : ℕ, 2 ≤ d → d ≤ p - 1 → Even d →
    ∃ r : ℕ, p ≤ r ∧ r + d ≤ m ∧ r.Prime ∧ (r + d).Prime

theorem main :
    ∃ a : ℕ → ℕ,
      (∀ n : ℕ, 2 ≤ n → IsLeast {m | AdmissibleCutoff (nthPrime n) m} (a n)) ∧
      {n : ℕ | 2 ≤ n ∧ a n = 2 * nthPrime n - 1}.Finite ∧
      {n : ℕ | 3 ≤ n ∧ a n = a (n - 1)}.Infinite ∧
      ∀ n : ℕ, 2 ≤ n → a n ≤ 3 * nthPrime n := by
  sorry

end OMA.S_oeis_a309158
