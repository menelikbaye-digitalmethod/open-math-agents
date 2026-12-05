import Mathlib

open MeasureTheory Set Filter Polynomial
open scoped Topology Interval

namespace OMA.S_mo_244179

noncomputable def firstKind (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  t^(n-2*(n/2)) * ∑ i ∈ Finset.range (n/2+1), a i * t^(2*i)

noncomputable def reversePolynomial (r : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (r+1), C (a (r-j)) * X^j

noncomputable def inverseSqrt (h u : ℝ) : ℝ :=
  (1-h^2*u)^(-(1/2):ℝ)

noncomputable def kernel (P : Polynomial ℝ) (h k u : ℝ) : ℝ :=
  (P.eval u)⁻¹^2 * inverseSqrt h u * inverseSqrt k u

noncomputable def kernelCoeff (P : Polynomial ℝ) (h k : ℝ) (j : ℕ) : ℝ :=
  iteratedDeriv j (kernel P h k) 0 / j.factorial

noncomputable def radialDensity (n : ℕ) (a : ℕ → ℝ) (h k t : ℝ) : ℝ :=
  ((firstKind n a t)^2 * Real.sqrt (t^2-h^2) * Real.sqrt (t^2-k^2))⁻¹

noncomputable def radialIntegral (n : ℕ) (a : ℕ → ℝ) (h k ρ : ℝ) : ℝ :=
  ∫ t in Ioi ρ, radialDensity n a h k t

noncomputable def harmonic (n : ℕ) (a : ℕ → ℝ) (h k ρ μ ν : ℝ) : ℝ :=
  (2*(n : ℝ)+1) * firstKind n a μ * firstKind n a ν *
    firstKind n a ρ * radialIntegral n a h k ρ

noncomputable def integratedCoeff (n : ℕ) (d : ℕ → ℝ) (j : ℕ) : ℝ :=
  d j / (2*(n : ℝ)+2*(j : ℝ)+1)

noncomputable def lead0 (P : Polynomial ℝ) : ℝ := (P.coeff 0)⁻¹^2

noncomputable def lead1 (P : Polynomial ℝ) (h k : ℝ) : ℝ :=
  (h^2+k^2)/2*lead0 P - 2*P.coeff 1*(P.coeff 0)⁻¹^3

noncomputable def lead2 (P : Polynomial ℝ) (h k : ℝ) : ℝ :=
  (3*h^4+2*h^2*k^2+3*k^4)/8*lead0 P
    -(h^2+k^2)*P.coeff 1*(P.coeff 0)⁻¹^3
    -2*P.coeff 2*(P.coeff 0)⁻¹^3+3*(P.coeff 1)^2*(P.coeff 0)⁻¹^4

noncomputable def expansionCoeff (n : ℕ) (P : Polynomial ℝ) (h k : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), P.coeff i * integratedCoeff n (kernelCoeff P h k) (j-i)

noncomputable def angularPrefactor (n : ℕ) (a : ℕ → ℝ) (μ ν : ℝ) : ℝ :=
  (2*(n : ℝ)+1) * firstKind n a μ * firstKind n a ν

theorem main : ∀ (n : ℕ) (a : ℕ → ℝ) (h k : ℝ), a (n/2) ≠ 0 →
    let P := reversePolynomial (n/2) a
    (∀ j, P.coeff j = if j ≤ n/2 then a (n/2-j) else 0) ∧
    (expansionCoeff n P h k 0 = P.coeff 0*lead0 P/(2*(n : ℝ)+1) ∧
      expansionCoeff n P h k 1 =
        P.coeff 0*lead1 P h k/(2*(n : ℝ)+3) + P.coeff 1*lead0 P/(2*(n : ℝ)+1) ∧
      expansionCoeff n P h k 2 =
        P.coeff 0*lead2 P h k/(2*(n : ℝ)+5) + P.coeff 1*lead1 P h k/(2*(n : ℝ)+3) +
          P.coeff 2*lead0 P/(2*(n : ℝ)+1)) ∧
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ ρ μ ν : ℝ, 0 < ρ → (ρ⁻¹)^2 < r →
      IntegrableOn (radialDensity n a h k) (Ioi ρ) ∧
      HasSum (fun j => angularPrefactor n a μ ν * (ρ⁻¹)^(n+1) *
        (expansionCoeff n P h k j * ((ρ⁻¹)^2)^j)) (harmonic n a h k ρ μ ν) ∧
      ∀ N : ℕ, |harmonic n a h k ρ μ ν -
        ∑ j ∈ Finset.range N, angularPrefactor n a μ ν * (ρ⁻¹)^(n+1) *
          (expansionCoeff n P h k j * ((ρ⁻¹)^2)^j)| ≤
        |angularPrefactor n a μ ν * (ρ⁻¹)^(n+1)| * M * (((ρ⁻¹)^2)/r)^N / (1-(ρ⁻¹)^2/r) := by
  sorry

end OMA.S_mo_244179
