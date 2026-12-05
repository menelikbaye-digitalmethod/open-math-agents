import Mathlib

/-!
# Trace powers of the phase-sum matrix
Source: https://mathoverflow.net/questions/334778

One formula for arbitrary k uses the coefficients of the remainder of
X^k modulo the characteristic polynomial of DW. Only trace powers of
degree less than the matrix size need to be precomputed. The remainder
can be computed by repeated squaring modulo the characteristic polynomial.
-/

namespace OMA.S_mo_334778

open Polynomial

noncomputable def phaseMatrix (N M : ℕ) (β : Fin N → ℂ) (θ : Fin N → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal β * Matrix.of (fun i j =>
    ∑ m ∈ Finset.range M, Complex.exp (-(m : ℂ) * Complex.I * Real.pi * θ i j))

theorem main : ∀ (N M k : ℕ) (β : Fin N → ℂ) (θ : Fin N → Fin N → ℝ),
    let A := phaseMatrix N M β θ
    let P := (X : Polynomial ℂ) ^ k %ₘ A.charpoly
    (A ^ k).trace = ∑ j ∈ Finset.range N, P.coeff j * (A ^ j).trace := by
  sorry

end OMA.S_mo_334778
