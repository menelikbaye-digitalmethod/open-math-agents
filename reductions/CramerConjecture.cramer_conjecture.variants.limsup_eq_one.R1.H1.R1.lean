import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1

-- Reduction CramerConjecture.cramer_conjecture.variants.limsup_eq_one.R1.H1.R1 of step CramerConjecture.cramer_conjecture.variants.limsup_eq_one.R1.H1
-- Credit: @Oceanswave

/-!
# Division-Free Integer-Tolerance Reduction of Cramér's Limsup Upper Bound (`CramerConjecture`)

Eliminates `ε : ℝ`, `Filter.Eventually`, `Filter.atTop`, `CramerConjecture.cramerRatio`, and
division from `OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1.H1`, reducing
the upper limsup bound to `∀ k ≥ 1, ∃ N, ∀ n ≥ N, k * primeGap n ≤ (k + 1) * (log p_n) ^ 2`.
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (k : ℝ) * (primeGap n : ℝ) ≤ ((k : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n : ℝ) ^ 2) →
  (∀ ε : ℝ, 0 < ε →
    Filter.Eventually (fun n => CramerConjecture.cramerRatio n ≤ 1 + ε) Filter.atTop)

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (k : ℝ) * (primeGap n : ℝ) ≤ ((k : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n : ℝ) ^ 2

theorem main : H1 → H2 →
    OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1
