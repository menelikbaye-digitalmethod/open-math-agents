import Mathlib

namespace OMA.S_oeis_a270776

open Finset

/-- The integer upper k-th root in Broughan's ABC weakening. -/
def upperRoot (k n : ℕ) : ℕ :=
  if n = 0 then 0
  else n.primeFactors.prod fun p => p ^ ((n.factorization p + k - 1) / k)

/-- ABC-(k, ε), in the form of Definition 1.1 in Broughan's paper. -/
noncomputable def abc (k : ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a b : ℤ, a.natAbs.Coprime b.natAbs → a * b * (a + b) ≠ 0 →
    (max a.natAbs (max b.natAbs (a + b).natAbs) : ℝ) ≤
    C * (upperRoot k (a * b * (a + b)).natAbs : ℝ) ^ (1 + ε)

/-- Under the displayed ABC assumption, the least prime in the
definition of A270776 exists at each index n >= 2. -/
theorem main : ∀ (n k : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ k → 0 < ε →
    1 / (1 / ε + 1) + 1 / (k : ℝ) ≤ Real.log 2 / (24 * Real.log n) →
    abc k ε →
    ∃ p : ℕ, IsLeast {q : ℕ | q.Prime ∧ n ^ (q - 1) % q ^ 2 ≠ 1} p := by
  sorry

end OMA.S_oeis_a270776
