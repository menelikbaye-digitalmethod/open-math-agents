import Mathlib

/-!
# A322121: Composite numbers m such that b^(m-1) == 1 (mod (b^2-1)*m) has a solution b.

Source: https://oeis.org/A322121
Credit: @Squee451

Data: 25, 49, 65, 85, 91, 121, 125, 133, 145, 169, 185, 205, 217, 221, 247, 259, 265, 289, ...

Conjecture (in the entry's comments; the entry is by Thomas Ordowski, Nov 27 2018): If m is a
composite number such that b^(m-1) == 1 (mod (b^2-1)m) for some base b, then m is a strong
pseudoprime to some base a in the range 2 <= a <= m-2.
(The comment continues "Thus, these numbers m are probably a proper subset of A181782"; the
inclusion follows from the conjecture, and properness is not part of this statement.)
The same conjecture is recorded in the companion entry A322120 (the least such m for each b).

Conventions.
* The base `b` is at least 2, so that the modulus `(b^2-1)*m` is positive (with `b = 1` the
  modulus would be 0); the entry's smallest solutions are b = 7, 18, 8, 13, 3, 3, 57, 11, ...
* `m` composite: `1 < m` and `m` not prime.
* `m` is a strong pseudoprime to base `a`: writing `m - 1 = 2^s * d` with `d` odd, either
  `a^d ≡ 1 (mod m)` or `a^(2^r * d) ≡ -1 (mod m)` for some `r < s`. Here `-1` is written `m - 1`.
  The hypothesis forces `m` to be odd, so `s ≥ 1`; `m` being composite is part of the hypothesis.
-/

namespace OMA.S_oeis_a322121

/-- `m` passes the strong (Miller-Rabin) test to base `a`. -/
def StrongProbablePrime (m a : ℕ) : Prop :=
  ∃ s d : ℕ, Odd d ∧ m - 1 = 2 ^ s * d ∧
    (a ^ d ≡ 1 [MOD m] ∨ ∃ r : ℕ, r < s ∧ a ^ (2 ^ r * d) ≡ m - 1 [MOD m])

theorem main : ∀ b m : ℕ, 2 ≤ b → 1 < m → ¬ m.Prime →
    b ^ (m - 1) ≡ 1 [MOD (b ^ 2 - 1) * m] →
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ m - 2 ∧ StrongProbablePrime m a := by
  sorry

end OMA.S_oeis_a322121
