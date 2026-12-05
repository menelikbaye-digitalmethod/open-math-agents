import Mathlib

namespace OMA.S_arxiv_2608_11372

/-- The closed formula for the odd spectral coefficient in Theorem 3.1.
The cotangent times the squared cosecant is cos(angle) / sin(angle)^3. -/
private noncomputable def coefficient (N k : ℕ) : ℝ :=
  let angle := (k : ℝ) * Real.pi / (2 * (N : ℝ))
  (1 / 4 : ℝ) * Real.sqrt (2 / (N : ℝ)) * Real.cos angle / Real.sin angle ^ 3

/-- Conjecture 6.2 of https://arxiv.org/abs/2608.11372.
For an odd index k with gcd(N,k) > 1, the degree over the rationals
of the spectral coefficient is either φ(N / gcd(N,k)) or twice that. -/
theorem main :
    ∀ N k : ℕ, 3 ≤ N → 1 ≤ k → k < N → Odd k → 1 < Nat.gcd N k →
      let c := coefficient N k
      let phi := Nat.totient (N / Nat.gcd N k)
      IsAlgebraic ℚ c ∧
        ((minpoly ℚ c).natDegree = phi ∨ (minpoly ℚ c).natDegree = 2 * phi) := by
  sorry

end OMA.S_arxiv_2608_11372
