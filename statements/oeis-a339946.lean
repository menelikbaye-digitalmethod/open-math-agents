import Mathlib

/-!
# Bala's prime-level supercongruence a_m(p) ≡ a_m(1) (mod p^5) for A339946

Source: https://oeis.org/A339946
Conjecture: Peter Bala (Mar 2022)

A339946 is a(n) = [x^n] 1/P_n((1 - x)/(1 + x)), where P_n is the Legendre polynomial. Bala's
entry: "For m a positive integer, define am(n) = [x^(m*n)] 1/LegendreP(n,(1 - x)/(1 + x)). We
conjecture that the supercongruence am(p) == am(1) ( mod p^5 ) holds for all primes p >= 7."
(The entry's other conjecture, a(n p^k) ≡ a(n p^(k-1)) (mod p^(3k)) for p ≥ 5, is not stated here.)

`P_n(t)` is `P̃_n((1 - t)/2)` with `P̃_n = Polynomial.shiftedLegendre n`; the power series
`(1 - x)/(1 + x)` has constant term 1 and `P_n(1) = 1`, so `P_n((1-x)/(1+x))` is invertible in
`ℚ⟦X⟧`. The values `am m n` are rationals and the congruence modulo `p^5` is stated as
`am m p - am m 1 = p^5 z` for an integer `z` (both values are in fact integers). The definitions
follow the Apache-2.0 formalization of Wentao Li (github.com/VictorLiwentao/fc-palomar-proofs,
`OeisA339946`).
-/

namespace OMA.S_oeis_a339946

open PowerSeries

/-- The Legendre polynomial `P_n(t) = P̃_n((1 - t)/2)` over `ℚ`. -/
noncomputable def legendreP (n : ℕ) : Polynomial ℚ :=
  (Polynomial.map (Int.castRingHom ℚ) (Polynomial.shiftedLegendre n)).comp
    (Polynomial.C (1 / 2) * (1 - Polynomial.X))

/-- The power series `(1 - x)/(1 + x)`. -/
noncomputable def mobius : ℚ⟦X⟧ := (1 - X) * (1 + X)⁻¹

/-- Bala's `a_m(n) = [x^(mn)] 1/P_n((1 - x)/(1 + x))`; `a_1` is A339946. -/
noncomputable def am (m n : ℕ) : ℚ := coeff (m * n) (Polynomial.aeval mobius (legendreP n))⁻¹

/-- **Bala's conjecture**: for every `m ≥ 1` and every prime `p ≥ 7`,
`a_m(p) ≡ a_m(1) (mod p^5)`. -/
theorem main :
    ∀ (m : ℕ), 1 ≤ m → ∀ (p : ℕ), p.Prime → 7 ≤ p →
      ∃ z : ℤ, am m p - am m 1 = (p : ℚ) ^ 5 * z := by
  sorry

end OMA.S_oeis_a339946
