import Mathlib

/-!
# A133154: a conjecture of Granville on m^j + j ≡ 0 (mod p)

Source: https://oeis.org/A133154
Credit: @jarrettbranch

A133154: `a(n)` is the smallest `m ≤ p-1` such that `p-1` is the only value of `j` in
`1 ≤ j ≤ 2p` for which `m^j + j ≡ 0 (mod p)`, where `p` is the `n`-th prime (`0` if there is
none): `0, 0, 0, 2, 7, 11, 2, ...`. The entry records: *Andrew Granville ... made the following
conjecture: "For some n with 1<=n<=p-1, there does not exist a value of j, with 1 <= j <= 2p,
other than j=p-1, for which n^j+j == 0 (mod p)." Max Alekseyev's calculations confirm that the
conjecture is true for the primes between 5 and 10^5.*

Conventions:
* The conjecture fails for `p = 2, 3, 5` (`a(1) = a(2) = a(3) = 0`), and it was checked for the
  primes above 5. So `main` states it for primes `p ≥ 7`.
* For `1 ≤ m ≤ p - 1`, Fermat gives `m^(p-1) + (p-1) ≡ 0 (mod p)`, so `j = p - 1` is always a
  solution. The conjecture says some `m` has no other solution `j` in `[1, 2p]`.
-/

namespace OMA.S_oeis_a133154

/-- Granville's conjecture (OEIS A133154): for every prime `p ≥ 7` there is `m` with
`1 ≤ m ≤ p - 1` such that no `j ∈ [1, 2p]` other than `p - 1` has `m^j + j ≡ 0 (mod p)`. -/
theorem main : ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j := by
  sorry

end OMA.S_oeis_a133154
