import Mathlib

/-!
# OEIS A122535: Relative frequencies of consecutive prime gap ratios

https://oeis.org/A122535 records Andres Cicuttin's conjecture that equal
consecutive prime gaps occur less frequently than each of six specified ratios.
Here frequency is compared by eventual counts among the first `N` prime triples.
-/

namespace OMA.S_oeis_a122535

noncomputable def primeGap (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k

noncomputable def ratioCount (N numerator denominator : ℕ) : ℕ :=
  ((Finset.range N).filter fun k =>
    denominator * primeGap (k + 1) = numerator * primeGap k).card

theorem main :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ r ∈ ({(1, 2), (2, 1), (3, 2), (2, 3), (1, 3), (3, 1)} : Finset (ℕ × ℕ)),
        ratioCount N 1 1 < ratioCount N r.1 r.2 := by
  sorry

end OMA.S_oeis_a122535
