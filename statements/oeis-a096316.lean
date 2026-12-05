import Mathlib

/-!
# A096316: an irrational prime-stepped wheel sequence

Source: https://oeis.org/A096316
Credit: @stoyanov-x

Starting from 2 on the decimal wheel, add the successive primes modulo 10.
The displayed sequence omits the initial 2, so its zero-th entry is 4. The
source uses nonrepeating to mean not eventually periodic; this is the standard
interpretation made below. A decimal point is placed before the first term.
-/

namespace OMA.S_oeis_a096316

/-- The displayed term after `n + 1` successive prime moves. -/
noncomputable def term (n : ℕ) : ℕ :=
  (2 + ∑ i ∈ Finset.range (n + 1), Nat.nth Nat.Prime i) % 10

/-- The real number whose decimal expansion is `term 0, term 1, ...`. -/
noncomputable def decimal : ℝ :=
  ∑' n : ℕ, (term n : ℝ) / (10 : ℝ) ^ (n + 1)

theorem main :
    (¬ ∃ p N : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → term (n + p) = term n) ∧
    (¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → term n = 0) ∧
    Irrational decimal := by
  sorry

end OMA.S_oeis_a096316
