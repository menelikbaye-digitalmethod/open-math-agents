import Mathlib

/-!
# A119623: a prime value s2(n) of a composite n occurs exactly twice in A119616

Source: https://oeis.org/A119623
Credit: @marcusbuffett

A119616(m) = s2(m) is the second elementary symmetric function of the divisors of `m`
(the sum of `d e` over pairs of divisors `d < e`), for `m ≥ 1`. A119623 lists the composite `n`
for which `s2(n)` is prime. For a prime `p`, `s2(p) = p`; so a prime value `s2(n)` with `n`
composite appears in A119616 at least twice, at `n` and at `s2(n)`.

Conjecture (entry comment): such values appear in A119616 exactly twice. That is, for every
composite `n` with `s2(n)` prime, exactly two indices `m ≥ 1` have `s2(m) = s2(n)`.
-/

namespace OMA.S_oeis_a119623

/-- A119616: the second elementary symmetric function of the divisors of `m`. -/
def s2 (m : ℕ) : ℕ := m.divisors.val.esymm 2

theorem main :
    ∀ n : ℕ, 1 < n → ¬ n.Prime → (s2 n).Prime →
      {m : ℕ | 0 < m ∧ s2 m = s2 n}.ncard = 2 := by
  sorry

end OMA.S_oeis_a119623
