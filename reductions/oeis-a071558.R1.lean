import OMAStatements.S_oeis_a071558

-- Reduction oeis-a071558.R1 of oeis-a071558.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (17261 < n, n ≤ 20000); H2 is the open tail n > 20000.
-- Search (kit/search/a071558.py, gmpy2): for 17261 < n ≤ 200000 a witness k exists and a(n) < sqrt(n)·log(n) (largest ratio a(n)/(sqrt(n) log n) = 0.973).
-- H1 is the finite range n ≤ 20000; H2 (n > 20000) is the open tail.

namespace OMA.R_oeis_a071558_R1

open OMA.S_oeis_a071558

/-- Finite range: the statement for `17261 < n` and `n ≤ 20000`. -/
def H1 : Prop := ∀ n : ℕ, 17261 < n → n ≤ 20000 → (∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (n * k - 1) ∧ Nat.Prime (n * k + 1)) ∧ (a n : ℝ) < Real.sqrt (n : ℝ) * Real.log (n : ℝ)

/-- Open tail: the statement for every `n > 20000`. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → (∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (n * k - 1) ∧ Nat.Prime (n * k + 1)) ∧ (a n : ℝ) < Real.sqrt (n : ℝ) * Real.log (n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071558.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a071558_R1
