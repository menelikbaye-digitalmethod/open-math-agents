import Mathlib

/-!
# A322120: a(n) is the smallest composite k such that n^(k-1) == 1 (mod (n^2-1)*k).

Source: https://oeis.org/A322120
Credit: @Squee451

Data (offset 2): 341, 91, 91, 217, 481, 25, 65, 91, 91, 133, 133, 85, 781, 341, 91, 91, 25, 49, ...

Conjecture (in the entry's comments; the entry is by Thomas Ordowski, Nov 27 2018): if m is a
composite number such that b^(m-1) == 1 (mod (b^2-1)m) for some b, then m is a strong pseudoprime
to some base a in the range 2 <= a <= m-2.
(The comment continues "Thus, probably every term a(n) is in A181782", which follows from it.)

Conventions.
* `b ≥ 2`, as for the index of the sequence (offset 2); then the modulus `(b^2-1)*m` is positive.
  (With `b = 1` the modulus would be 0.)
* `m` composite: `1 < m` and `m` not prime.
* `m` is a strong pseudoprime to base `a`: writing `m - 1 = 2^s * d` with `d` odd, either
  `a^d ≡ 1 (mod m)` or `a^(2^r * d) ≡ -1 (mod m)` for some `r < s`. Here `-1` is written `m - 1`.
  The hypothesis forces `m` to be odd, so `s ≥ 1`; `m` being composite is part of the hypothesis.
  For example `341 = 11 * 31` with `b = 2`: `340 = 2^2 * 85` and `2^85 ≡ 32`, `32^2 ≡ 1 (mod 341)`,
  so 341 is not a strong pseudoprime to base 2, but it is one to base 16:
  `16^85 = 2^340 ≡ 1 (mod 341)`.
-/

namespace OMA.S_oeis_a322120

/-- `m` passes the strong (Miller-Rabin) test to base `a`. -/
def StrongProbablePrime (m a : ℕ) : Prop :=
  ∃ s d : ℕ, Odd d ∧ m - 1 = 2 ^ s * d ∧
    (a ^ d ≡ 1 [MOD m] ∨ ∃ r : ℕ, r < s ∧ a ^ (2 ^ r * d) ≡ m - 1 [MOD m])

theorem main : ∀ b m : ℕ, 2 ≤ b → 1 < m → ¬ m.Prime →
    b ^ (m - 1) ≡ 1 [MOD (b ^ 2 - 1) * m] →
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ m - 2 ∧ StrongProbablePrime m a := by
  sorry

end OMA.S_oeis_a322120
