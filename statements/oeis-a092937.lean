import Mathlib

/-!
# A092937: most frequent prime gaps around even numbers

Source: https://oeis.org/A092937
Credit: @retiredrats

For each n, take the gap between the primes immediately below and above
each even integer from 4 through 10^n, and choose the smallest most frequent
gap. The conjectured increase to higher multiples of six is expressed as
eventual divisibility by six and divergence to infinity.
-/

namespace OMA.S_oeis_a092937

open Filter

/-- The gap between the strictly preceding and strictly following primes. -/
noncomputable def surroundingPrimeGap (m : ℕ) : ℕ :=
  sInf {q : ℕ | m < q ∧ q.Prime} - sSup {p : ℕ | p < m ∧ p.Prime}

/-- Count the even integers in the prescribed range with the given gap. -/
noncomputable def gapFrequency (n d : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 (10 ^ n / 2)).filter fun k => surroundingPrimeGap (2 * k) = d).card

/-- A maximizing gap, choosing the smallest gap when the counts are tied. -/
def IsMostFrequent (n d : ℕ) : Prop :=
  (∀ e : ℕ, gapFrequency n e ≤ gapFrequency n d) ∧
    ∀ e : ℕ, gapFrequency n e = gapFrequency n d → d ≤ e

/-- The selected gaps are eventually multiples of six and tend to infinity. -/
theorem main :
    ∃ a : ℕ → ℕ, (∀ n : ℕ, 0 < n → IsMostFrequent n (a n)) ∧
      (∀ᶠ n in atTop, 6 ∣ a n) ∧ Tendsto a atTop atTop := by
  sorry

end OMA.S_oeis_a092937
