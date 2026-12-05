import Mathlib

/-!
# The k-tuple conjecture for OEIS A218851

Source: https://oeis.org/A218851
Tuple condition: https://oeis.org/A218851/a218851.pdf (Conjecture 2)

Use the exact OEIS sequence and the consecutive-index tuple condition from
the linked conjecture. The statement formalizes the refutation. In fact, the
gap between terms two indices apart tends to infinity.
-/

namespace OMA.S_oeis_a218851

noncomputable def sequence (n : ℕ) : ℤ :=
  2 * Int.floor
    (((n : ℝ) + Real.sin (n : ℝ) / (2 * Real.sin (1 / 2))) * Real.log (n : ℝ)) + 1

theorem main :
    ¬ ∀ (k : ℕ) (b : Fin k → ℕ), 0 < k → StrictMono b →
      (∀ i, 0 < b i) →
      {n : ℕ | 1 ≤ n ∧ ∀ i : Fin k,
        sequence (n + (i.val + 1)) = sequence n + 2 * (b i : ℤ)}.Infinite := by
  sorry

end OMA.S_oeis_a218851
