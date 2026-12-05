import Mathlib

/-!
# Primes `p` with `gcd{ord_p(q) : q ∣ p - 1} = 1` are rare

Source: https://mathoverflow.net/questions/185683
Credit: @petepp2

For a prime `p` let `F_p = gcd{ord_p(q) : q prime, q ∣ p - 1}`; e.g. `F₃ = 2`, `F₅ = 4`, `F₇ = 3`.
Primes with `F_p = 1` exist (`31, 307, 601, …`) but are rare: only `86` of the `78497` odd primes
below `10⁶`. The poser asks why `F_p = 1` holds so rarely (and why `F_p` is usually large).

We state the rarity as a precise statement: the primes with `F_p = 1` have relative density `0`
among all primes.
-/

namespace OMA.S_mo_185683

/-- `F_p = gcd{ord_p(q) : q prime, q ∣ p - 1}`. -/
noncomputable def F (p : ℕ) : ℕ := (p - 1).primeFactors.gcd fun q => orderOf (q : ZMod p)

/-- MathOverflow 185683: the primes `p` with `F_p = 1` have relative density zero. -/
theorem main : Filter.Tendsto
    (fun N : ℕ => ({p : ℕ | p ≤ N ∧ p.Prime ∧ F p = 1}.ncard : ℝ) / Nat.primeCounting N)
    Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_185683
