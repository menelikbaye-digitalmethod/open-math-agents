import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1

-- Reduction DirichletCharacter.simple_prop_one_hundred.R1.H2.R1 of step DirichletCharacter.simple_prop_one_hundred.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Zero-Count Proportion Reduction for Primitive Dirichlet L-Functions (`DirichletCharacter`)

Eliminates the existential little-o function `o : ℝ → ℝ`, `=o[atTop]`, `Filter.atTop`, and real
arithmetic in the zero-count inequality from `OMA.R_DirichletCharacter_simple_prop_one_hundred_R1.H2`,
reducing almost-all-distinct nontrivial zeros equivalently to
`∀ k ≥ 1, ∃ T₀, ∀ T ≥ T₀, (k - 1) * N (LFunction χ) T (2 * T) ≤ k * Nd (LFunction χ) T (2 * T)`.
-/

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1

open ZetaZeros Filter

def H1 : Prop :=
  (∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ k : ℕ, 1 ≤ k → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      (k - 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        k * Nd (DirichletCharacter.LFunction χ) T (2 * T)) →
  (∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (1 - o T) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        Nd (DirichletCharacter.LFunction χ) T (2 * T))

def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ k : ℕ, 1 ≤ k → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      (k - 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        k * Nd (DirichletCharacter.LFunction χ) T (2 * T)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1
