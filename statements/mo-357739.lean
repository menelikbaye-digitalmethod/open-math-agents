import Mathlib

/-!
# Recovering the nth prime from Riemann zeta zeros

Source: https://mathoverflow.net/questions/357739
Credit: bambi (MathOverflow question); uses the Riemann–von Mangoldt
explicit formula and Bertrand's postulate.

Use the symmetric zero sum, with zeros counted with multiplicity,
to evaluate the Chebyshev function at half-integers. Its difference
across m is log m for a prime m. For a proper prime power it is at
most half of log m, and for every other integer it is zero.
A threshold of three quarters of log m therefore extracts the prime
predicate. The nth prime is recovered by a bounded count of these
threshold crossings, with zero-based indexing.
-/

namespace OMA.S_mo_357739

def InStrip (ρ : ℂ) : Prop :=
  0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0

noncomputable def zerosThrough (x : ℝ) (T : ℕ) : ℝ := by
  classical
  exact (∑ᶠ ρ : ℂ, if InStrip ρ ∧ |ρ.im| ≤ (T : ℝ) then
    ((analyticOrderAt riemannZeta ρ).toNat : ℂ) *
      Complex.exp ((Real.log x : ℂ) * ρ) / ρ else 0).re

noncomputable def chebyshevFromZeros (x : ℝ) : ℝ :=
  x - Filter.limUnder Filter.atTop (zerosThrough x) - Real.log (2 * Real.pi) -
    (1 / 2) * Real.log (1 - (x ^ 2)⁻¹)

def PrimeFromZeros (m : ℕ) : Prop :=
  2 ≤ m ∧ (3 / 4) * Real.log m <
    chebyshevFromZeros ((m : ℝ) + 1 / 2) - chebyshevFromZeros ((m : ℝ) - 1 / 2)

noncomputable def countBelow (m : ℕ) : ℕ := by
  classical
  exact ((Finset.range m).filter PrimeFromZeros).card

theorem main :
    (∀ x : ℝ, 1 < x → ∃ L : ℝ, Filter.Tendsto (zerosThrough x) Filter.atTop (nhds L)) ∧
    (∀ m : ℕ, PrimeFromZeros m ↔ Nat.Prime m) ∧
    (∀ n : ℕ, ∃! m : ℕ, m ≤ 2 ^ (n + 1) ∧ PrimeFromZeros m ∧ countBelow m = n) := by
  sorry

end OMA.S_mo_357739
