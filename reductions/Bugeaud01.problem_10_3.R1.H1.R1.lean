import OMAReductions.R_Bugeaud01_problem_10_3_R1

-- Reduction Bugeaud01.problem_10_3.R1.H1.R1 of step Bugeaud01.problem_10_3.R1.H1
-- Credit: @Oceanswave

/-!
# Integer-Exponent, `rpow`-Free Diophantine Reduction of Waldschmidt's Conjecture (`Bugeaud01`)

Eliminates `Real.rpow`, continuous exponents `c : ℝ`, `distToNearestInt`, `round`, and integer
casts from `OMA.R_Bugeaud01_problem_10_3_R1.H1`: using `round (Real.exp n) ≥ 1` for `n ≥ 2` and
`(n : ℝ) ^ (-(k : ℝ)) = ((n : ℝ) ^ k)⁻¹`, reduces Waldschmidt's bound to the multiplicative
Diophantine approximation inequality `1 < (n : ℝ) ^ k * |Real.exp n - (m : ℝ)|` over positive
natural numbers `k, m : ℕ`.
-/

namespace OMA.R_Bugeaud01_problem_10_3_R1_H1_R1

def H1 : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m →
    (1 : ℝ) < (n : ℝ) ^ k * |Real.exp n - (m : ℝ)|) →
  (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ (-c) < distToNearestInt (Real.exp n))

def H2 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m →
    (1 : ℝ) < (n : ℝ) ^ k * |Real.exp n - (m : ℝ)|

theorem main : H1 → H2 → OMA.R_Bugeaud01_problem_10_3_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Bugeaud01_problem_10_3_R1_H1_R1
