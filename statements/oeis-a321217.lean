import Mathlib

/-!
# OEIS A321217: Genocchi irregular primes

Source: https://oeis.org/A321217
Credit: Sudharsan Rajendiran

An odd prime `p` is Genocchi irregular (G-irregular) if it divides at least one of the Genocchi
numbers `G_2, G_4, ..., G_(p-3)`; A321217 lists these primes. Hu et al. (2019) conjectured that
the asymptotic density of this sequence within the primes is `1 - 3*A/(2*sqrt(e))` (about
0.659776), where `A` is Artin's constant (A005596).

Conventions: the Genocchi numbers are `G_n = 2*(1 - 2^n)*B_n` with Mathlib's Bernoulli numbers
`bernoulli n` (the sign convention of `B_1` does not matter here, only even `n >= 2` are used);
these are integers, and `p` divides `G_n` means `G_n = p*z` for an integer `z`. Artin's constant is
`A = prod over primes q of (1 - 1/(q*(q-1)))`, written as a `tprod` over `Nat.Primes`. Density within
the primes is the limit, as `x -> oo`, of the number of G-irregular primes `<= x` divided by
`primepi(x)`.
-/

namespace OMA.S_oeis_a321217

/-- The Genocchi number `G_n = 2*(1 - 2^n)*B_n`. -/
def genocchi (n : ℕ) : ℚ := 2 * (1 - 2 ^ n) * bernoulli n

/-- `p` is a Genocchi irregular prime: an odd prime dividing one of `G_2, G_4, ..., G_(p-3)`. -/
def IsGIrregular (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ∃ k : ℕ, 1 ≤ k ∧ 2 * k + 3 ≤ p ∧ ∃ z : ℤ, genocchi (2 * k) = (p : ℚ) * z

/-- Artin's constant `prod over primes q of (1 - 1/(q*(q-1)))` (A005596). -/
noncomputable def artin : ℝ := ∏' q : Nat.Primes, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))

/-- Conjecture (Hu et al.): the G-irregular primes have density `1 - 3*A/(2*sqrt(e))` among the
primes. -/
theorem main :
    Filter.Tendsto
      (fun x : ℕ => ({p : ℕ | p ≤ x ∧ IsGIrregular p}.ncard : ℝ) / (Nat.primeCounting x : ℝ))
      Filter.atTop (nhds (1 - 3 * artin / (2 * Real.sqrt (Real.exp 1)))) := by
  sorry

end OMA.S_oeis_a321217
