import Mathlib

/-!
# An Integral Involving a Bessel Function, a Generalized Laguerre Polynomial, and a Gaussian

Source: https://mathoverflow.net/questions/403616 (Corne Koks, 2021-09-10).

Question: Evaluate, for every integer `p ≥ 0`, the integral
`∫_0^∞ q³ (∫_0^∞ J₀(q r) e^{-r² / 2} L_p¹(r²) r² dr)² dq`,
where `J₀` is the Bessel function of the first kind of order `0` and `L_p¹` is the generalized
Laguerre polynomial of degree `p` and parameter `1`.

Conventions:
* `genLaguerre p α x = ∑_{k=0}^p (-1)^k * C(p + α, p - k) * x^k / k!` is the standard generalized
  Laguerre polynomial `L_p^α(x)`.
* `besselJ0 z = (1 / (2 π)) ∫_0^{2π} cos (z sin θ) dθ` is the standard integral representation of
  the order-`0` Bessel function of the first kind `J₀(z)`.
* `main` states the exact closed-form value `(p + 1) * (2 p + 1) / 2` for all `p : ℕ`.
-/

namespace OMA.S_mo_403616

open MeasureTheory

/-- The generalized Laguerre polynomial `L_p^α(x)` for `p, α : ℕ`. -/
noncomputable def genLaguerre (p α : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p + 1),
    (-1 : ℝ) ^ k * (Nat.choose (p + α) (p - k) : ℝ) * x ^ k / (k.factorial : ℝ)

/-- The Bessel function of the first kind of order `0`, via its integral representation
`J₀(z) = (1 / (2 π)) ∫_0^{2π} cos(z sin θ) dθ`. -/
noncomputable def besselJ0 (z : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (z * Real.sin θ)

/-- Exact closed-form evaluation of the Hankel-Laguerre-Gaussian integral for all `p : ℕ`. -/
theorem main :
    ∀ p : ℕ,
      ∫ q in Set.Ioi (0 : ℝ),
        q ^ 3 * (∫ r in Set.Ioi (0 : ℝ),
          besselJ0 (q * r) * Real.exp (-r ^ 2 / 2) * genLaguerre p 1 (r ^ 2) * r ^ 2) ^ 2 =
        ((p + 1 : ℝ) * (2 * p + 1 : ℝ)) / 2 := by
  sorry

end OMA.S_mo_403616
