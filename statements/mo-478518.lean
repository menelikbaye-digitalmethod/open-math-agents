import Mathlib

/-! # Deeper meaning behind the occurrence of the factor log q / i in Deninger's results
https://mathoverflow.net/questions/478518 -/

namespace OMA.S_mo_478518

/-- At a finite place the exponents over a nonzero multiplier form a coset
of the kernel of the time-`log q` exponential. Translation by a lift of the
multiplier and multiplication by `log q / (2πi)` identify this coset with
`ℤ`. This scaling is the reciprocal of the unique positively oriented
primitive step. The Euler operator at infinity, in contrast, reads off the
integral degree of each monomial directly. -/
theorem main :
    (∀ (q : ℝ), 1 < q → ∀ (lam : ℂ), lam ≠ 0 →
      let a := Complex.log lam / (Real.log q : ℂ)
      let c := (Real.log q : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)
      (∀ s : ℂ, 1 - lam * Complex.exp (-(Real.log q : ℂ) * s) = 0 ↔
        ∃ k : ℤ, c * (s - a) = (k : ℂ)) ∧
      (∀ d : ℂ, 0 < d.im →
        (∀ s : ℂ, 1 - lam * Complex.exp (-(Real.log q : ℂ) * s) = 0 ↔
          ∃ k : ℤ, s = a + (k : ℂ) * d) → d⁻¹ = c)) ∧
    (∀ n : ℕ, (Polynomial.X : Polynomial ℂ) *
      Polynomial.derivative (Polynomial.X ^ n) = (n : ℂ) • Polynomial.X ^ n) := by
  sorry

end OMA.S_mo_478518
