import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R3
import Mathlib

-- Reduction of AlspachConjecture.alspach_conjecture.variants.even.R3.H2
-- Credit: @vantawhiteout
-- Splits the parameter q at 100.

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R3_H2_R1

open SimpleGraph AlspachConjecture

def H1 : Prop :=
  ∀ (q : ℕ) (m : Multiset ℕ),
    q ≤ 100 →
    (∀ k ∈ m, 3 ≤ k ∧ k + 2 ≤ 2 * q) → m.sum + 2 * q = 2 * q * q →
    m.count 4 < q - 1 →
      ∃ C : Multiset (Cycle ((completeGraph (Fin q)).comap (Prod.fst (β := Bool)))),
        IsCycleDecomposition _ C ∧ lengths C = m

def H2 : Prop :=
  ∀ (q : ℕ) (m : Multiset ℕ),
    100 < q →
    (∀ k ∈ m, 3 ≤ k ∧ k + 2 ≤ 2 * q) → m.sum + 2 * q = 2 * q * q →
    m.count 4 < q - 1 →
      ∃ C : Multiset (Cycle ((completeGraph (Fin q)).comap (Prod.fst (β := Bool)))),
        IsCycleDecomposition _ C ∧ lengths C = m

theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R3.H2 := by
  intro h1 h2 q m hkm hsum hcount
  by_cases h : q ≤ 100
  · exact h1 q m h hkm hsum hcount
  · exact h2 q m (by omega) hkm hsum hcount

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R3_H2_R1
