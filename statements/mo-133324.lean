import Mathlib

/-!
# A long interval can be biased toward a CRT product set

Source: https://mathoverflow.net/questions/133324

Length much larger than each prime modulus does not force approximate
independence. For every prescribed length ratio C, two distinct primes p < q
admit an initial interval of length N at least C*q in the CRT group of order
p*q where the density of the product of the lower halves of the residue
classes exceeds its whole-group density by at least one eighth.
-/

namespace OMA.S_mo_133324

def halfResidues (p q N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun x => x % p < p / 2 ∧ x % q < q / 2

theorem main : ∀ C : ℕ, ∃ p q N : ℕ,
    p.Prime ∧ q.Prime ∧ p < q ∧ 0 < N ∧ C * q ≤ N ∧ N ≤ p * q ∧
    (1 : ℚ) / 8 + (halfResidues p q (p * q)).card / ((p : ℚ) * q) ≤
      (halfResidues p q N).card / (N : ℚ) := by
  sorry

end OMA.S_mo_133324
