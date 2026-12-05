import Mathlib

/-!
# A361969: Numbers k with a single solution x to the equation uphi(x) = k, where uphi is the unitary totient function (A047994).

Source: https://oeis.org/A361969
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A361969 (Amiram Eldar, Apr 01 2023), Carmichael
conjecture quoted in the second comment: According to Carmichael's totient function conjecture,
there are no numbers with a single solution x to the corresponding equation phi(x) = k, with
Euler's totient function (A000010).

Conventions:
* The sequence has offset 1 (data 3, 7, 14, 15, 31, 54, 62, 63, 127, 154, 174, 182, ...).
* phi is `Nat.totient`, and solutions x are positive integers (Mathlib sets phi(0) = 0, which is
  not an Euler totient value of a positive integer). The conjecture says that whenever phi(x) = k
  for some x >= 1, there is another y >= 1, y != x, with phi(y) = k.
-/

namespace OMA.S_oeis_a361969

/-- The conjecture recorded in A361969. -/
theorem main : ∀ k x : ℕ, 1 ≤ x → Nat.totient x = k → ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y =
    k := by
  sorry

end OMA.S_oeis_a361969
