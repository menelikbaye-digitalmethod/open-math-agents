import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2

-- Reduction EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjecture.R2.H2.R1 of step EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjecture.R2.H2
-- Credit: @Oceanswave

/-!
# Mod-6 Prime Filter and Unfolded `Finset.Ico` Level Criterion (`EswarathasanLevineConjecture`)

Adds the exact mod-6 filter `p % 6 = 1 ∨ p % 6 = 5` satisfied by every prime `p ∈ {83, 127, 397}`
and every prime `p > 547`, raises the empty-level index floor to `2 ≤ k` (levels `0` and `1` are
nonempty for all `p ≥ 5` by Eswarathasan–Levine's inclusion `{p - 1, p ^ 2 - p, p ^ 2 - 1} ⊆ J_p`),
and unfolds `harmonicNumDivisibleSet p` on `Finset.Ico (p ^ k) (p ^ (k + 1))` directly to
`¬ ((p : ℤ) ∣ (harmonic n).num)`.
-/

namespace OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1

open EswarathasanLevineConjecture

def H1 : Prop :=
  (∀ p : ℕ, p.Prime → (p % 6 = 1 ∨ p % 6 = 5) → (547 < p ∨ p = 83 ∨ p = 127 ∨ p = 397) →
    ∃ k : ℕ, 2 ≤ k ∧ ∀ n ∈ Finset.Ico (p ^ k) (p ^ (k + 1)),
      ¬ ((p : ℤ) ∣ (harmonic n).num)) →
  (∀ p : ℕ, p.Prime → (547 < p ∨ p = 83 ∨ p = 127 ∨ p = 397) →
    ∃ k : ℕ, ∀ n ∈ harmonicNumDivisibleSet p, ¬ (p ^ k ≤ n ∧ n < p ^ (k + 1)))

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 6 = 1 ∨ p % 6 = 5) → (547 < p ∨ p = 83 ∨ p = 127 ∨ p = 397) →
    ∃ k : ℕ, 2 ≤ k ∧ ∀ n ∈ Finset.Ico (p ^ k) (p ^ (k + 1)),
      ¬ ((p : ℤ) ∣ (harmonic n).num)

theorem main : H1 → H2 → OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1
