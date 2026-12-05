import OMAStatements.S_oeis_a144105
import Mathlib

/-!
# Reduction oeis-a144105.R1: Firoozbakht's conjecture and its weak form up to 50, and the open tail

The statement joins Firoozbakht's conjecture `p_(n+1) ^ (1/(n+1)) < p_n ^ (1/n)` and its weaker
form `(log p_(n+1) / log p_n) ^ n < e`, for every `n ≥ 1`. The range is the one of the
reduction `Firoozbakht.firoozbakht_conjecture.R1` of this repository (credit @dogaozden).

* `H1`: Firoozbakht's inequality for `1 ≤ n ≤ 50`, from `p_(n+1) ^ n < p_n ^ (n+1)` on the first
  `51` primes.
* `H2`: the weak inequality for `1 ≤ n ≤ 50`, from the same integer inequalities and
  `(1 + 1/n) ^ n < e`.
* `H3`: both inequalities for `n > 50`, the open tail.
-/

-- Reduction oeis-a144105.R1 of oeis-a144105
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a144105_R1

/-- Firoozbakht's inequality for `1 ≤ n ≤ 50`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 50 → (OMA.S_oeis_a144105.p (n+1) : ℝ) ^ ((1:ℝ) / ((n:ℝ) + 1)) < (OMA.S_oeis_a144105.p n : ℝ) ^ ((1:ℝ) / (n:ℝ))

/-- The weak inequality for `1 ≤ n ≤ 50`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 50 → (Real.log (OMA.S_oeis_a144105.p (n+1) : ℝ) / Real.log (OMA.S_oeis_a144105.p n : ℝ)) ^ n < Real.exp 1

/-- Both inequalities for `n > 50`: the open tail. -/
def H3 : Prop := ∀ n : ℕ, 50 < n → ((OMA.S_oeis_a144105.p (n+1) : ℝ) ^ ((1:ℝ) / ((n:ℝ) + 1)) < (OMA.S_oeis_a144105.p n : ℝ) ^ ((1:ℝ) / (n:ℝ))) ∧ (Real.log (OMA.S_oeis_a144105.p (n+1) : ℝ) / Real.log (OMA.S_oeis_a144105.p n : ℝ)) ^ n < Real.exp 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a144105.main := by
  intro h1 h2 h3 n hn
  by_cases c : n ≤ 50
  · exact ⟨h1 n hn c, h2 n hn c⟩
  · exact h3 n (by omega)

end OMA.R_oeis_a144105_R1
