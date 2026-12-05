import Mathlib

/-!
# A negative real root of largest modulus for a characteristic polynomial

Source: https://arxiv.org/abs/2202.10607, Proposition 1, case 2(a) (Claire M. Postlethwaite and
Rob Sturman, "Stability of heteroclinic cycles in rings of coupled oscillators")

The paper studies the characteristic polynomial
P(z) = z^q + z^(q-1) + ... + z^J - δ (z^(J-1) + ... + z + 1) of a transition matrix, where
1 ≤ J ≤ q are integers and δ > 0 is real. Case 2(a) of Proposition 1 says that when q > J, J is odd
and q is even, the root of P of largest modulus is a negative real root r₋; in particular it lies
beyond the positive real root r₊ in modulus.

Modelling notes. Only case 2(a) of Proposition 1 is formalized, and of that case only the
largest-modulus assertion: there is a real root r < 0 of P such that every complex root of P has
modulus at most |r| = -r, and every positive real root ρ of P satisfies ρ < -r. The further count in
case 2(a) of the roots inside the circle of radius |r₋| (and how many are complex), and cases 1 and
2(b) of the proposition, are not stated here. The modulus bound is stated with ≤, which is what
holds for all odd J < q with q even (for instance other roots of the same modulus can occur when
J and q + 1 have a common factor).
-/

namespace OMA.S_arxiv_2202_10607

/-- The characteristic polynomial of the paper,
`P(z) = z^q + ... + z^J - δ (z^(J-1) + ... + z + 1)`, as a function on `ℂ`. -/
noncomputable def P (J q : ℕ) (δ : ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc J q, z ^ k - (δ : ℂ) * ∑ k ∈ Finset.range J, z ^ k

theorem main : ∀ (J q : ℕ) (δ : ℝ), J < q → Odd J → Even q → 0 < δ →
    ∃ r : ℝ, r < 0 ∧ P J q δ (r : ℂ) = 0 ∧
      (∀ z : ℂ, P J q δ z = 0 → ‖z‖ ≤ -r) ∧
      (∀ ρ : ℝ, 0 < ρ → P J q δ (ρ : ℂ) = 0 → ρ < -r) := by
  sorry

end OMA.S_arxiv_2202_10607
