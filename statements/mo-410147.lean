import Mathlib

namespace OMA.S_mo_410147

/-- Euclidean length of the peripheral class `pμ + qL`, with the surgery
convention that the coefficient `p/q` kills `pμ + qL`. -/
noncomputable def peripheralLength (μ L : ℂ) (p q : ℝ) : ℝ :=
  ‖(p : ℂ) * μ + (q : ℂ) * L‖

/-- Covolume of the peripheral translation lattice. -/
noncomputable def cuspArea (μ L : ℂ) : ℝ :=
  |μ.re * L.im - μ.im * L.re|

/-- The area-normalized squared-length form for Dehn surgery coefficients. -/
noncomputable def surgeryForm (μ L : ℂ) (p q : ℝ) : ℝ :=
  peripheralLength μ L p q ^ 2 / cuspArea μ L

/-- Title: Signature and cusp geometry of hyperbolic knots.
Source: https://mathoverflow.net/questions/410147

The established signature estimate and maximal-cusp theorems are inputs.
`K` indexes the hyperbolic knots, with their marked maximal-cusp translations
`μ` and `L`; `E k p q` means the filling killing `pμ + qL` is non-hyperbolic.
The meridian length bound is the maximal cusp waist-size bound; the upper
bound on exceptional filling lengths is the contrapositive of the 6-theorem.
The first conclusion localizes exceptional surgery coefficients using the
signature. The second identifies the natural slope as the normalized mixed
coefficient of the classical cusp squared-length form used in Dehn surgery.
-/
theorem main :
    ∀ {K : Type*} (σ : K → ℤ) (vol inj : K → ℝ)
    (μ L : K → ℂ) (E : K → ℤ → ℤ → Prop) (c₁ c₂ : ℝ),
    (∀ k, 0 < cuspArea (μ k) (L k)) →
    (∀ k, 1 ≤ ‖μ k‖) →
    (∀ k, |2 * (σ k : ℝ) - (L k / μ k).re| ≤
      c₁ * vol k * inj k ^ (-3 : ℤ) + c₂) →
    (∀ k p q, Int.gcd p q = 1 → E k p q →
      peripheralLength (μ k) (L k) p q ≤ 6) →
    (∀ k p q, Int.gcd p q = 1 → E k p q →
      |(p : ℝ) + (q : ℝ) * (L k / μ k).re| ≤ 6 ∧
      (q ≠ 0 → |(p : ℝ) / (q : ℝ) + 2 * (σ k : ℝ)| ≤
        6 / |(q : ℝ)| + (c₁ * vol k * inj k ^ (-3 : ℤ) + c₂))) ∧
    (∀ k, (∀ p q : ℝ, surgeryForm (μ k) (L k) p q =
      surgeryForm (μ k) (L k) 1 0 *
        ((p + q * (L k / μ k).re)^2 + (q * (L k / μ k).im)^2)) ∧
      (L k / μ k).re =
        (surgeryForm (μ k) (L k) 1 1 - surgeryForm (μ k) (L k) 1 (-1)) /
        (4 * surgeryForm (μ k) (L k) 1 0)) := by sorry

end OMA.S_mo_410147
