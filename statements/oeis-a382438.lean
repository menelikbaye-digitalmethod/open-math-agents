import Mathlib

/-!
# OEIS A382438: non-prime-powers k all of whose rad-k residues have radical dividing k

Source: https://oeis.org/A382438
Credit: Sudharsan Rajendiran

A382438 lists the numbers `k` in A024619 (positive integers that are not prime powers, so `k > 1`)
such that every residue `r` in row `k` of A381801 satisfies `rad(r) ∣ k`. Row `k` of A381801 is the
set of residues `r = m mod k` of the numbers `m` with `rad(m) ∣ k`. The entry conjectures that 12 and
24 are the only nonsquarefree numbers in this sequence.

Conventions: for a positive integer `m`, `rad(m) ∣ k` means every prime factor of `m` divides `k`,
written `∀ p ∈ m.primeFactors, p ∣ k`. The residue `r = 0` (which appears in the rows, as in the
entry's examples) is accepted, matching `Nat.primeFactors 0 = ∅`. With this reading the sequence
starts 6, 12, 14, 24, 39, 62, 155, 254, 3279, 5219 as in the data. The conjecture is stated as: a
number `k` is a nonsquarefree term of the sequence iff `k = 12` or `k = 24`.
-/

namespace OMA.S_oeis_a382438

/-- `k` is a term of A382438. -/
def InSeq (k : ℕ) : Prop :=
  1 < k ∧ ¬ IsPrimePow k ∧
    ∀ m : ℕ, 0 < m → (∀ p ∈ m.primeFactors, p ∣ k) → ∀ p ∈ (m % k).primeFactors, p ∣ k

theorem main : ∀ k : ℕ, (InSeq k ∧ ¬ Squarefree k) ↔ (k = 12 ∨ k = 24) := by
  sorry

end OMA.S_oeis_a382438
