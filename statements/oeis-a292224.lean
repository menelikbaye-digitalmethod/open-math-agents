import Mathlib

/-!
# OEIS A292224: Infinitely many prime triples of each diameter-six pattern

Source: https://oeis.org/A292224
Credit: @MLGSW4G

The entry conjectures infinitely many triples of each of the two forms
`(p, p + 2, p + 6)` and `(p, p + 4, p + 6)`. The starting primes in the two
claims are independent. The bound `n ≥ 7` in the entry is on the size of the
interval of admissible offsets, not on the starting prime `p`.
-/

namespace OMA.S_oeis_a292224

theorem main :
    Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime} ∧
      Set.Infinite {p : ℕ | p.Prime ∧ (p + 4).Prime ∧ (p + 6).Prime} := by
  sorry

end OMA.S_oeis_a292224
