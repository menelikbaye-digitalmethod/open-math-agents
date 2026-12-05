import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1

-- Reduction ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.R1.H2.R1 of step ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Sorted Unit-`ℓ₁` Normal-Form Reduction of the Manickam–Miklós–Singhi Conjecture (`ManickamMiklosSinghiConjecture`)

Reduces the open core `OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1.H2`
to monotone weight vectors `x : Fin n → ℝ` normalized to unit `ℓ₁`-norm `∑ v, |x v| = 1`:
the zero vector is immediate from `C(n - 1, k - 1) ≤ C(n, k)`, and every nonzero vector is sorted
via `Tuple.sort` and rescaled by `(∑ v, |x v|)⁻¹` without changing `nonnegSubsetCount n k x`.
-/

namespace OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1

open Finset ManickamMiklosSinghiConjecture

def H1 : Prop :=
  (∀ (n k : ℕ), 2 ≤ k → 4 * k ≤ n → n < 8 * k ^ 2 → ¬ k ∣ n →
    ∀ x : Fin n → ℝ, Monotone x → ∑ v, x v = 0 → ∑ v, |x v| = 1 →
      (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x) →
  (∀ (n k : ℕ), 2 ≤ k → 4 * k ≤ n → n < 8 * k ^ 2 → ¬ k ∣ n →
    ∀ x : Fin n → ℝ, ∑ v, x v = 0 → (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x)

def H2 : Prop :=
  ∀ (n k : ℕ), 2 ≤ k → 4 * k ≤ n → n < 8 * k ^ 2 → ¬ k ∣ n →
    ∀ x : Fin n → ℝ, Monotone x → ∑ v, x v = 0 → ∑ v, |x v| = 1 →
      (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x

theorem main : H1 → H2 →
    OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1
