import Mathlib

/-!
# A268037: Numbers k where d(k+2) divides k and d(k) divides k+2

Source: https://oeis.org/A268037

Numbers `k >= 1` such that the number of divisors of `k + 2` divides `k` and the number of
divisors of `k` divides `k + 2`. Dickson's conjecture implies there are infinitely many such `k`.
-/

namespace OMA.S_oeis_a268037

theorem main :
    {k : ℕ | 0 < k ∧ (k + 2).divisors.card ∣ k ∧ k.divisors.card ∣ k + 2}.Infinite := by
  sorry

end OMA.S_oeis_a268037
