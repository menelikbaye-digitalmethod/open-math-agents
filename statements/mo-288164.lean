import Mathlib

/-!
# MathOverflow 288164: Asymptotic formula, polynomial, irrational number and uniformly distribution

Source: https://mathoverflow.net/questions/288164
Credit: @YevhenDiachenko0

Problem 2 of the post asks: for an irrational number `α`, a polynomial `P` with integer
coefficients and `Q(m) = m ^ k + 1`, is it true that
`lim_{N → ∞} #{1 ≤ n ≤ N | ∃ m ∈ ℕ, [P(n) α] = m ^ k + 1} / N ^ (1 / k) = 1`?
It is stated as the assertion that this holds for every irrational `α`, every `P ∈ ℤ[X]` and
every positive integer `k`.

Conventions:
* `[x]` is the floor `⌊x⌋`; `m` ranges over `ℕ` including `0` (the refutation only uses
  values `m ≥ 1`, so it also covers the reading `ℕ = {1, 2, ...}`).
* `P` is any polynomial with integer coefficients, as in Problem 2 (the refutation uses
  `P(n) = n + 1`, whose coefficients are positive, as in the sentence before Problem 2).
* The count is the cardinality of the finite set of such `n`, cast to `ℝ`, and `N ^ (1 / k)` is
  the real power.
-/

namespace OMA.S_mo_288164

/-- `#{1 ≤ n ≤ N | ∃ m ∈ ℕ, ⌊P(n) α⌋ = m ^ k + 1}`. -/
noncomputable def count (α : ℝ) (P : Polynomial ℤ) (k N : ℕ) : ℕ :=
  {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ m : ℕ, ⌊((P.eval (n : ℤ) : ℤ) : ℝ) * α⌋ = (m : ℤ) ^ k + 1}.ncard

/-- The conjectured asymptotic formula of Problem 2. -/
theorem main : ∀ α : ℝ, Irrational α → ∀ P : Polynomial ℤ, ∀ k : ℕ, 0 < k →
    Filter.Tendsto (fun N : ℕ => (count α P k N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / k))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_288164
