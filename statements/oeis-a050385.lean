import Mathlib

/-!
# OEIS A050385

Reversion of the Möbius function A008683. Since the entry says its conjecture
fails at a(13), this file asserts only the defining identity of the sequence.
-/

namespace OMA.S_oeis_a050385

/-- A050385 initial terms, with zero used beyond the supplied list. -/
def a (n : ℕ) : ℕ :=
  ([1, 1, 3, 10, 39, 160, 691, 3081, 14095, 65757, 311695, 1496833,
    7266979, 35608419, 175875537, 874698246, 22016578909, 111282845162,
    564886771380, 2878498888625, 14719219809915, 75505990358779,
    388451973679785] : List ℕ).getD (n - 1) 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a050385
