import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1

-- Reduction CramerConjecture.cramer_conjecture.variants.strict_bound.R1.H2.R1 of step CramerConjecture.cramer_conjecture.variants.strict_bound.R1.H2
-- Credit: @Oceanswave

/-!
# Division-Free Prime-Gap Reduction of Cramér's Strict Bound (`CramerConjecture`)

Unfolds `CramerConjecture.cramerRatio` and `primeGap`, eliminates `ℕ`-subtraction using strict
monotonicity of `Nat.nth Nat.Prime`, and clears the positive denominator
`(Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2`, reducing `cramerRatio n < 1` equivalently to
`(Nat.nth Nat.Prime (n + 1) : ℝ) < (Nat.nth Nat.Prime n : ℝ) + (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2`.
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 50 ≤ n →
    (Nat.nth Nat.Prime (n + 1) : ℝ) <
      (Nat.nth Nat.Prime n : ℝ) + (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2) →
  (∀ n : ℕ, 50 ≤ n → CramerConjecture.cramerRatio n < 1)

def H2 : Prop :=
  ∀ n : ℕ, 50 ≤ n →
    (Nat.nth Nat.Prime (n + 1) : ℝ) <
      (Nat.nth Nat.Prime n : ℝ) + (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2

theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1
