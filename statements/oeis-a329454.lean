import Mathlib

/-!
# OEIS A329454. A permutation conjecture for neighboring prime sums

Source: https://oeis.org/A329454
Credit: @retiredrats

Count pairs of positions in each window, so equal sums from different pairs
are counted with multiplicity. Lexicographic minimality is taken among infinite
sequences satisfying the window condition and having distinct terms.
-/

namespace OMA.S_oeis_a329454

/-- The number of unordered pairs of positions whose terms sum to a prime. -/
def primeSumCount (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun ij : Fin 4 × Fin 4 =>
    ij.1 < ij.2 ∧ (a (n + ij.1.val) + a (n + ij.2.val)).Prime).card

/-- An admissible sequence starts at zero and satisfies the condition in every window. -/
def admissible (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ Function.Injective a ∧ ∀ n : ℕ, primeSumCount a n = 3

/-- The lexicographically earliest admissible sequence is a permutation of the naturals. -/
theorem main : ∃ a : ℕ → ℕ, admissible a ∧
    (∀ b : ℕ → ℕ, admissible b → ∀ n : ℕ,
      (∀ i < n, a i = b i) → a n ≤ b n) ∧ Function.Surjective a := by
  sorry

end OMA.S_oeis_a329454
