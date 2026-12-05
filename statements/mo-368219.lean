import Mathlib

/-!
# Euler products that are polynomials: the Möbius criterion

Source: https://mathoverflow.net/questions/368219

The question asks about integer sequences `a` for which the Euler product
`Φ_a(z) = ∏_{n ≥ 1} (1 - z ^ n) ^ {a n}` is a polynomial, and how such special sequences are
described. Over `ℂ` every polynomial with constant term `1` factors as `∏_i (1 - λ_i z)`, and
`main` gives the exact criterion: `Φ_a = ∏_i (1 - λ_i z)` if and only if
`n * a n = ∑_{d e = n} μ d * (∑_i λ_i ^ e)` for every `n ≥ 1` (the cyclotomic identity; for
`1 - k z` these are the Witt necklace numbers). The infinite product is read coefficientwise: the
partial product over `n ≤ N` agrees with the polynomial in every degree `≤ N`.
-/

open PowerSeries

namespace OMA.S_mo_368219

/-- A power series with constant coefficient `1`, as a unit of `ℂ⟦X⟧`. -/
noncomputable def unitAtOne (f : PowerSeries ℂ) (h : constantCoeff f = 1) : (PowerSeries ℂ)ˣ :=
  ⟨f, f⁻¹, PowerSeries.mul_inv_cancel f (by simp [h]), PowerSeries.inv_mul_cancel f (by simp [h])⟩

/-- The factor `1 - z ^ d` as a unit of `ℂ⟦X⟧` (`d = 0` gives `1`; it is never used). -/
noncomputable def powerFactor (d : ℕ) : (PowerSeries ℂ)ˣ :=
  if hd : d = 0 then 1 else unitAtOne (1 - X ^ d) (by simp [hd])

/-- The factor `1 - c z` as a unit of `ℂ⟦X⟧`. -/
noncomputable def linearFactor (c : ℂ) : (PowerSeries ℂ)ˣ :=
  unitAtOne (1 - C c * X) (by simp)

/-- The partial Euler product `∏_{d = 1}^{N} (1 - z ^ d) ^ {a d}`. -/
noncomputable def eulerPrefix (a : ℕ → ℤ) (N : ℕ) : (PowerSeries ℂ)ˣ :=
  ∏ d ∈ Finset.Icc 1 N, powerFactor d ^ a d

/-- The polynomial `∏_i (1 - λ_i z)`. -/
noncomputable def spectral {I : Type} [Fintype I] (lam : I → ℂ) : (PowerSeries ℂ)ˣ :=
  ∏ i, linearFactor (lam i)

/-- The power sum `∑_i λ_i ^ n`. -/
def powerSum {I : Type} [Fintype I] (lam : I → ℂ) (n : ℕ) : ℂ :=
  ∑ i, lam i ^ n

theorem main : ∀ {I : Type} [Fintype I] (lam : I → ℂ) (a : ℕ → ℤ),
    (∀ N n : ℕ, n ≤ N →
      coeff n (eulerPrefix a N : PowerSeries ℂ) = coeff n (spectral lam : PowerSeries ℂ)) ↔
    ∀ n : ℕ, 0 < n → (n : ℂ) * (a n : ℂ) =
      ∑ e ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius e.1 : ℂ) * powerSum lam e.2 := by
  sorry

end OMA.S_mo_368219
