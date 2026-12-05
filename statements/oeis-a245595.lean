import Mathlib

/-!
# A245595: large Schröder numbers and Bell numbers modulo primes

Source: https://oeis.org/A245595
Credit: @jarrettbranch

A245595 is the unique integer `r` with `-prime(n)/2 < r <= prime(n)/2` such that
`S(n) == r (mod prime(n))`, where `S(n)` is the large Schröder number. The entry records Zhi-Wei
Sun's conjecture: *(i) For any integer n > 2, the term a(n) is nonzero, i.e., prime(n) does not
divide the large Schroeder number S(n). (ii) For any integer n > 2, prime(n) does not divide the
Bell number B(2*n) = A000110(2*n).* It then records: *Conjecture (i) fails for the first time for
n=20239789. In particular, a(20239789)=0. - Max Alekseyev, Oct 05 2015*

Conventions:
* Part (i) is refuted in the entry itself, so `main` states the remaining open part (ii).
* `prime(n)` is `Nat.nth Nat.Prime (n - 1)`. The Bell number `B(m)` is the number of set
  partitions of an `m`-element set: `Fintype.card (Finpartition (Finset.univ : Finset (Fin m)))`.
-/

namespace OMA.S_oeis_a245595

/-- The Bell number `B(m)`: the number of partitions of an `m`-element set. -/
noncomputable def bell (m : ℕ) : ℕ := Fintype.card (Finpartition (Finset.univ : Finset (Fin m)))

/-- Part (ii) of Sun's conjecture (OEIS A245595): for `n > 2`, `prime(n)` does not divide the Bell
number `B(2n)`. -/
theorem main : ∀ n : ℕ, 2 < n → ¬ Nat.nth Nat.Prime (n - 1) ∣ bell (2 * n) := by
  sorry

end OMA.S_oeis_a245595
