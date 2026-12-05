import OMAStatements.S_oeis_a007497

-- Reduction oeis-a007497.R1 of A007497: a(1) = 2, a(n) = sigma(a(n-1)).
-- Credit: @alpofreely
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a conjunction of two independent OEIS conjectures, and the first of them is a
-- two-sided estimate, so we split it into three self-contained statements: the lower bound, the
-- upper bound, and the divisibility claim.

namespace OMA.R_oeis_a007497_R1

open OMA.S_oeis_a007497

/-- Cloitre's lower bound: `a(n+1)/a(n) > (1/2) * log n` for `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (1 / 2 : ℝ) * Real.log n < (a (n + 1) : ℝ) / (a n : ℝ)

/-- Cloitre's upper bound: `a(n+1)/a(n) < 2 * log n` for `n ≥ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (a (n + 1) : ℝ) / (a n : ℝ) < 2 * Real.log n

/-- Ianakiev's conjecture: `9 ∣ a n` for every `n > 34`. -/
def H3 : Prop := ∀ n : ℕ, 34 < n → 9 ∣ a n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a007497.main := by
  intro h1 h2 h3
  exact ⟨fun n hn => ⟨h1 n hn, h2 n hn⟩, h3⟩

end OMA.R_oeis_a007497_R1
