import Mathlib

/-!
# Computing the mean-square error for independent circular Gaussian training

Source: https://mathoverflow.net/questions/146164

The leading square block and the lag vector are taken from the original complex
matrix. Positive semidefiniteness is the covariance hypothesis. The identity also
covers non-Toeplitz matrices. Each pilot has independent real and imaginary parts
of variance 1/2. The approximation evaluates a finite polynomial using only moments
of one pilot. The conclusion gives its limit and a deterministic finite-order error
bound. For the normalized pilots the energy has a Gamma(n,1) distribution, so its
second moment in the bound is n(n+1).
-/

open Matrix Filter MeasureTheory MvPolynomial ProbabilityTheory
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator MatrixOrder Topology

namespace OMA.S_mo_146164

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def scalar {n : ℕ} (a : ℝ) : Mat n := diagonal (fun _ => (a : ℂ))

noncomputable def observed {n : ℕ} (R : Mat n) (x : Fin n → ℂ) (lam : ℝ) : Mat n :=
  let X := diagonal x
  X * R * Xᴴ + scalar lam

/-- The exact matrix between the two lag vectors in the original question. -/
noncomputable def Q {n : ℕ} (R : Mat n) (x : Fin n → ℂ) (lam : ℝ) : Mat n :=
  (diagonal x)ᴴ * (observed R x lam)⁻¹ * diagonal x

noncomputable def shift {n : ℕ} (R : Mat n) (c : ℝ) : Mat n := scalar c - R

abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ

noncomputable def shrink (lam c : ℝ) (z : ℂ) : ℂ :=
  (Complex.normSq z / (lam + c * Complex.normSq z) : ℝ)

/-- Entry polynomial for walks of length k, with a vertex variable at each visit. -/
noncomputable def paths {n : ℕ} (C : Mat n) (k : ℕ) (i j : Fin n) : Pol n :=
  let D := Matrix.diagonal (fun i : Fin n => (MvPolynomial.X i : Pol n))
  ((D * C.map (MvPolynomial.C : ℂ →+* Pol n))^k * D : Matrix (Fin n) (Fin n) (Pol n)) i j

noncomputable def moment (μ : Measure ℂ) (lam c : ℝ) (k : ℕ) : ℂ :=
  ∫ z, shrink lam c z ^ k ∂μ

/-- Product-measure expectation from one-dimensional marginal moments. -/
noncomputable def average {n : ℕ} (μ : Measure ℂ) (lam c : ℝ) (p : Pol n) : ℂ :=
  ∑ d ∈ p.support, p.coeff d * ∏ i, moment μ lam c (d i)

noncomputable def energy {n : ℕ} (x : Fin n → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

noncomputable def quadratic {n : ℕ} (r : Fin n → ℂ) : Mat n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A : Mat n => ∑ i, ∑ j, (star (r i) * r j) * A i j
       map_add' := by intro a b; simp [mul_add,Finset.sum_add_distrib]
       map_smul' := by intro z a; simp [Finset.mul_sum, mul_left_comm] } : Mat n →ₗ[ℂ] ℂ)

noncomputable def approximation {n : ℕ} (R : Mat n) (r : Fin n → ℂ) (c : ℝ) (m : ℕ) : Pol n :=
  ∑ k ∈ Finset.range m, ∑ i, ∑ j, MvPolynomial.C (star (r i)*r j) * paths (shift R c) k i j

/-- Each real coordinate of the two-dimensional standard normal is scaled to variance 1/2. -/
noncomputable def pilotMap : ℂ →L[ℝ] ℂ :=
  (Real.sqrt 2)⁻¹ • ContinuousLinearMap.id ℝ ℂ

noncomputable def pilotLaw : Measure ℂ := (stdGaussian ℂ).map pilotMap

/-- Delete the last row and column. For Toeplitz inputs this is also the bottom-right block. -/
def corner {n : ℕ} (A : Mat (n+1)) : Mat n := A.submatrix Fin.castSucc Fin.castSucc

/-- Delete the first entry of the first column. -/
def lagVector {n : ℕ} (A : Mat (n+1)) : Fin n → ℂ := fun i => A i.succ 0

noncomputable def expectedRisk {n : ℕ} (A : Mat (n+1)) (lam : ℝ) : ℂ :=
  let B := corner A
  let r := lagVector A
  ∫ x : Fin n → ℂ, (1 - star r ⬝ᵥ ((Q B x lam) *ᵥ r)) ∂(Measure.pi fun _ : Fin n => pilotLaw)

/-- Use the first m terms of the centered resolvent expansion. -/
noncomputable def riskApprox {n : ℕ} (A : Mat (n+1)) (lam c : ℝ) (m : ℕ) : ℂ :=
  1 - average pilotLaw lam c (approximation (corner A) (lagVector A) c m)

theorem main :
    ∀ {n : ℕ} [NeZero n] (A : Mat (n+1)) (lam c : ℝ),
    A.PosSemidef → 0 < lam → 0 < c → ‖corner A‖ ≤ c →
    Tendsto (riskApprox A lam c) atTop (𝓝 (expectedRisk A lam)) ∧
    ∀ m : ℕ, ‖riskApprox A lam c (m+1)-expectedRisk A lam‖ ≤
      (‖quadratic (lagVector A)‖ * c / (((m+1:ℕ):ℝ)*lam^2)) *
      ∫ x : Fin n → ℂ, energy x ^ 2 ∂(Measure.pi fun _ : Fin n => pilotLaw) := by
  sorry

end OMA.S_mo_146164
